# Exact bridge-and-torch costs below the large-population threshold

This note answers the first question under “Remarks and open questions” in [Nyam-Osor and Claude, 18 October 2026](https://github.com/gameruchral71-ctrl/bridge-torch/blob/ace2ace96c8b9e8e5ad85c5d1fc32946af6c8112/paper/main.tex).
The model is the consecutive-time problem of [Ern and Sayson](https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.pdf). Person $i$ takes $i$ units of time. A trip carries the torch with a nonempty group of at most $c$ people and takes the time of its slowest member. The minimum total time for everyone to reach the opposite bank is $T_c(n)$. Return groups may have any legal size.

## Theorem

For $c\ge2$ and $c<n\le 5c-4$, put
$$
k=1+\left\lfloor\frac{n-2}{c-1}\right\rfloor.
$$
Then
$$
T_c(n)=kn-\binom{k}{2}c+d_k,
\qquad (d_2,d_3,d_4,d_5)=(2,5,8,12).
$$
The band indexed by $k$ consists of $(k-1)(c-1)+2\le n\le k(c-1)+1$. In particular, this covers all $c<n<5c-5$ and extends two integers beyond that range.

## Lower bound

Suppose a schedule has $m$ forward trips and $m-1$ returns. Counting passenger crossings gives $mc\ge n+m-1$, hence $m\ge k$. Write $e=m-k$. Sort the forward durations in decreasing order as $M_0,\ldots,M_{m-1}$. Let $R$ be the total return time and let $Q(h)$ count returns of duration at most $h$.

Fix $0\le s<k$ and a nonnegative integer $h$. Count passengers with labels above $M_s$ or at most $h$. There are $n-M_s+\min(h,M_s)$ such people. Every one must cross once more forward than backward, and each of the $Q(h)$ short returns carries at least one such person. The first $s$ forward trips in sorted order have at most $sc$ seats. Each of the other $m-s$ trips carries at most $\min(h,M_s)$ counted people. It follows that
$$
 M_s+sc+(m-s-1)h \ge n+Q(h).
$$

Choose a number $L$ and let $h_0,\ldots,h_{k-1}$ be zeros followed by $1,\ldots,L-1$. A return of duration $i$ contributes $i+\max(0,L-i)\ge L$ to $R+\sum_s Q(h_s)$. The $e$ remaining forward trips cost at least $e$. Summing the displayed inequalities gives a lower bound of $kn-\binom{k}{2}c$ plus
$$
 e + L(m-1) - \sum_{s=0}^{k-1}(m-s-1)h_s.
$$

| Case | $L$ | Additional lower bound |
|---|---|---|
| $k=2$ | $2$ | $2+2e$ |
| $k=3$ | $3$ | $5+e$ |
| $k=4$ | $3$ | $8+e$ |
| $k=5$, $e=0$ | $4$ | $12$ |
| $k=5$, $e\ge1$ | $3$ | $11+e$ |

In each case this proves the claimed lower bound.

## Matching schedules

Put $a=n-(k-1)(c-1)$, so $2\le a\le c$.

For $k=2,3$, person $1$ accompanies the $c-1$ slowest remaining people and returns alone. Repeat for a total of $k-1$ such pairs of trips. Finally everyone remaining crosses together. The cost is
$$
\sum_{j=0}^{k-1}\big(n-j(c-1)\big)+(k-1)
=kn-\binom{k}{2}c+\binom{k}{2}+k-1.
$$

For $k=4,5$, send people $1,\ldots,a$ together and return person $1$. Send the $c$ slowest people together and return person $2$. This leaves $1,2$ and people $a+1,\ldots,n-c$ on the starting bank. Person $1$ now accompanies the $c-1$ slowest remaining people and returns alone, repeating this pair of trips $k-3$ times in total. The remaining $c$ people cross together. The cost is
$$
a+1+n+2+\sum_{j=0}^{k-3}\big(n-c-j(c-1)\big)+(k-3)
=kn-\binom{k}{2}c+d_k.
$$

The proof is formalized in `SmallBridge.lean`, with main theorem `BridgeTorch.below_threshold`.
