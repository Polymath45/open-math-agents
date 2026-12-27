# Exact recurrences for the bridge and torch problem

[Read the five-page proof](BridgeTorch.pdf) · [Lean proof and certified algorithms](BridgeRecurrence.lean) · [Kernel replay log](verification/lean.log)

This directory answers the two questions in the last section of [Nyam-Osor and Claude, 18 October 2026](https://github.com/gameruchral71-ctrl/bridge-torch/blob/ace2ace96c8b9e8e5ad85c5d1fc32946af6c8112/paper/main.tex). The main result concerns the **second question**, which asks for weights for square and exponential times. We construct the weights and obtain exact optimal costs for every positive population and capacity at least two. We also prove a recurrence for arbitrary strictly increasing positive integer crossing times.

The torch starts with everyone on the left. Each trip carries the torch and a nonempty group of at most $c$ people. In either direction the duration is the largest crossing time among the group. Write $T(n)$ for the least total time to move the first $n$ people to the right. Return trips may carry multiple people.

## Exact costs

For the crossing times $f_i$ below, take $b$ and $L$ from the table.

| $f_i$ | $b$ | $L$ |
|---|---|---|
| $i^2$ | $\min(c,4)$ | $9$ |
| $2^i$ | $\min(c,3)$ | $10$ |
| $i^d$ for integral $d\ge3$ | $2$ | $1+2\cdot2^d$ |
| $a^i$ for integral $a\ge3$ | $2$ | $a+2a^2$ |

The initial values are $T(n)=f_n$ for $1\le n\le c$ and $T(c+r)=f_{c+r}+f_1+f_{r+1}$ for $1\le r<b$. For $n\ge b$,

$$
T(n+c)=T(n)+f_{n+c}+L-\varepsilon(n).
$$

The correction is zero except for $2^i$ with $c\ge3$ and $n=c+1$, where it equals 2. For instance, $T(9)=558$ when $f_i=2^i$ and $c=4$.

The declarations `ConvexTorch.powerCost_optimal` and `ConvexTorch.exponentialCost_optimal` prove that the executable functions below give an attainable cost and that every legal schedule costs at least that much.

```lean
import BridgeRecurrence
open ConvexTorch

#eval powerCost 2 4 13       -- 298
#eval exponentialCost 2 4 9  -- 558
```

## Arbitrary strictly increasing integer times

Choose any $k$ minimizing $W(r)/(r-1)$ for $2\le r\le c$, where $W(r)=f_r+\sum_{i=1}^r f_i$. For all sufficiently large $n$,

$$
T(n+c(k-1))=T(n)+W(k)+\sum_{j=1}^{k-1} f_{n+cj}.
$$

See `ConvexTorch.arbitrary_times` and `ConvexTorch.exists_recurrence`. This theorem proves existence of a threshold. The four families above have explicit starting points.

## Consecutive times and prior work

[SmallBridge.lean](SmallBridge.lean) and [its written proof](SmallBridge.md) address the first question for $f_i=i$. They give a closed formula on $c<n\le5c-4$. An independent prior [preprint record by Abdurrahman Çakır](https://doi.org/10.5281/zenodo.25688911), registered on 27 December 2026, announces a solution for all positive populations for consecutive times and $c\ge4$. No novelty is claimed here for consecutive times. The supplied program in the October draft's repository helped identify the numerical pattern for this case.

Other relevant references include [Backhouse and Truong, The capacity-C torch problem](https://doi.org/10.1016/j.scico.2015.01.003) and [Thang Pang Ern and Gerard Sayson, Some Generalizations of the Bridge and Torch Problem](https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.html). No earlier resolution of the second question was identified in the searches made on 27 December 2026. This is not a claim of worldwide priority or peer review.

## Reproduction

Run the following commands in this directory with Lean's toolchain manager installed. The manifest pins Mathlib to revision `0df444a360eaa60ab8c11dca51a86af692955474` for Lean 4.33.1.

```bash
lake exe cache get
bash verify.sh
```

The check compiles both Lean files with warnings treated as errors, inspects the axioms of the named results and replays the new declarations using Lean's `leanchecker`. This is a second pass through the Lean kernel. Every audited theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

For the independent shortest-path comparison, run

```bash
c++ -std=c++17 -O3 tests/CrossingCheck.cpp -o crossing-check
./crossing-check
```

The search enumerates every legal crossing in both directions for each visited state. It computes 637 optima and checks 364 instances of the four exact recurrences and 47 instances of the consecutive-time formula, as well as upper bounds. The [recorded output](verification/cross.log) includes example populations before the general recurrence has stabilized.

## Attribution

OpenAI Codex with GPT-6 agents developed the arguments, wrote the text and Lean proofs, and ran the checks at the direction of Polymath45. This is an independent research contribution on a fork. It has no upstream Left to Solve acceptance or review status.
