// Pair-list operations called by find_nine.py. Rows are stored as 32 signed
// 16-bit coordinates. Each of four blocks contains eight adjacent differences.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace {
using U = std::uint64_t;
using H = std::uint32_t;
using V = std::array<short, 32>;
using F = std::array<float, 32>;
using IJ = std::array<int, 2>;

struct Candidate {
    float score;
    int i, j;
    bool operator<(const Candidate& other) const { return score < other.score; }
};

inline H mix(U x) { return H(x * 0x9e3779b97f4a7c15ull >> 32); }

int bucket_count(int m) {
    int n = 1;
    while (n < 2*m) n *= 2;
    return n;
}

// A bucket can contain several valid partners. Retain the whole chain.
struct Table {
    int mask;
    std::vector<int> head, next;
    std::vector<U> keys;

    Table(int m) : mask(bucket_count(m)-1), head(mask+1,-1), next(m), keys(m) {}

    void insert(U key, int i) {
        keys[i] = key;
        int h = mix(key) & mask;
        next[i] = head[h];
        head[h] = i;
    }
};

// An additive hash for the coordinates selected at the current stage.
inline U key(const V& row, int d, const int* coords) {
    U z = 0;
    for (int j = 0; j < d; j++) z = z*1024 + row[coords[j]];
    return z;
}

// At the last merge the first coordinate is already fixed for each cut.
// The three remaining coordinates have small ranges near the targets.
inline int code(int x, int y, int z) { return (x*64+y)*64+z; }
inline int triple(const V& x, int i) { return code(x[i+8],x[i+16],x[i+24]); }
}  // namespace

// Form a sublist of pairs having the requested sum in d selected
// coordinates. Keep the pairs closest to the target in the remaining
// coordinates. Return their sums and parent indices.
extern "C" int merge2(int n, int m, const V* a, const V* b,
                      int d, const int* coords, const V* target,
                      const F* mu, const F* weight, int cap,
                      IJ* result, V* rows) {
    Table t(m);
    U wanted = key(*target, d, coords);
    for (int j = 0; j < m; j++) t.insert(wanted-key(b[j],d,coords),j);

    std::vector<Candidate> cand;
    cand.reserve(2*cap+1);
    float maxscore = 1e30;
    for (int i = 0; i < n; i++) {
        U k = key(a[i], d, coords);
        for (int j = t.head[mix(k)&t.mask]; j != -1; j = t.next[j]) {
            if (t.keys[j] != k) continue;
            float score = 0;
            for (int r = 0; r < 32; r++) {
                float dev = (a[i][r]+b[j][r]) - (*mu)[r];
                score += (*weight)[r]*dev*dev;
            }
            if (score < maxscore) cand.push_back({score,i,j});
            if (cand.size() >= 2*cap) {
                std::nth_element(cand.begin(), cand.begin()+cap, cand.end());
                maxscore = cand[cap].score;
                cand.resize(cap);
            }
        }
    }
    if (cand.size() > cap) {
        std::nth_element(cand.begin(), cand.begin()+cap, cand.end());
        cand.resize(cap);
    }
    int h = 0;
    for (auto& x : cand) {
        result[h] = {x.i,x.j};
        for (int r = 0; r < 32; r++) rows[h][r] = a[x.i][r]+b[x.j][r];
        h++;
    }
    return h;
}

// Hash the two cuts with fewest possible target triples. For each row of
// the first list and each allowed target on those two cuts, look up possible
// partners in the second list. Test the six remaining cuts by table lookup.
// Python checks the full, unpacked target and all digit products exactly.
extern "C" int finalpair(int n, int m, const V* a, const V* b, const int* cuts,
                         const int* sizes, const V* values, IJ* result) {
    std::vector<unsigned char> allowed(8 << 18);
    const V* rows[8];
    constexpr int offset = 32*4096+32*64+32;
    for (int i = 0; i < 8; i++) {
        rows[i] = values;
        for (int j = 0; j < sizes[i]; j++) {
            int z = offset+triple(*values++,i);
            if ((unsigned)z < (1<<18)) allowed[(i<<18)+z] = 1;
        }
    }
    int h = cuts[0], k = cuts[1];
    auto code2 = [](int x, int y) -> U { return (U)x*0x100000ull+y; };
    auto key2 = [&](const V& x) -> U { return code2(triple(x,h),triple(x,k)); };
    Table t(m);
    for (int j = 0; j < m; j++) t.insert(key2(b[j]),j);
    std::vector<U> wants;
    for (int x = 0; x < sizes[h]; x++) {
        for (int y = 0; y < sizes[k]; y++) {
            wants.push_back(code2(triple(rows[h][x],h),triple(rows[k][y],k)));
        }
    }
    for (int i = 0; i < n; i++) {
        U w = key2(a[i]);
        for (U s : wants) {
            U v = s-w;
            for (int j = t.head[mix(v)&t.mask]; j != -1; j = t.next[j]) {
                if (t.keys[j] != v) continue;
                int r = 2;
                for (; r < 8; r++) {
                    int c = cuts[r];
                    int z = offset+triple(a[i],c)+triple(b[j],c);
                    if ((unsigned)z >= (1<<18) || !allowed[(c<<18)+z]) break;
                }
                if (r == 8) {
                    *result = {i,j};
                    return 1;
                }
            }
        }
    }
    return 0;
}
