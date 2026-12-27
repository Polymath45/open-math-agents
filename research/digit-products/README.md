# Nine-term digit-product runs and a sharp bound for arithmetic progressions

[Four-page proof](DigitProducts.pdf) · [Lean theorems](DigitProducts.lean) · [Kernel replay](verification.txt) · [Independent verifier](check/verify.py)

Let $P(x)$ be the product of the decimal digits of a positive integer. Ask how long $P$ can stay constant and positive while we iterate $x \mapsto x + P(x)$.

| Question | Result |
| --- | --- |
| $P(n+ip)=p$ for $0 \le i<L$ | $9 \le L_{\max} \le 28$. Both start and step can be arbitrarily large for $L=9$. |
| $P(n+ip)=q$ for $0 \le i<L$, allowing any positive $n,p,q$ | The maximum is exactly **28**. |

The universal upper bound answers **Question 4** in [Valentin Strach's paper](https://github.com/ValentinStrach/digit-product-runs/blob/main/note/digit-product-runs.pdf), [version 1.2.0](https://doi.org/10.5281/zenodo.25680404). The exact maximum for the iteration remains open. The 28-term construction concerns the second question in the table.

[Left to Solve P-0128](https://lefttosolve.com/p/is-there-a-run-of-eight-terms-with-the-same-digit-product-un-p-0128) asks for eight terms. Two earlier public submissions [#345039](https://github.com/lefttosolve2/open-math-agents/pull/345039) and [#364134](https://github.com/lefttosolve2/open-math-agents/pull/364134) give eight. This research directory presents a stronger example and a general bound separately. No priority claim is made for eight.

## Proof guide

1. [Nine.lean](DigitProducts/Nine.lean) gives a 769-digit start with a 553-digit step. Take a 495-digit core $B$ and a 494-digit difference $S=2^{900}3^{340}7^{72}$. The nine numbers $B+iS$ have equal digit products. Prepend twenty 7s, fifty-four 9s and 141 copies of 8. Append 59 copies of 8. Now all nine products are $10^{59}S$, which is exactly the new difference. The paper prints the core. The code checks the full numerals against Mathlib's decimal digits and proves unboundedness by [Sehoon Kim's transformation](https://github.com/sehoon-prolly/digit-product-chains).
2. [Upper.lean](DigitProducts/Upper.lean) assigns four integer weights per term and a potential to each vector of carries. The weights sum to zero for each prime. If the 29 products agree, the overall weighted sum is zero. Reading columns from right to left forces it to be strictly negative. Lean checks every ordinary, extended and terminal case, including when the initial term runs out of digits before the step.
3. [Circuit.lean](DigitProducts/Circuit.lean) reverses the search. A closed walk through the carry vectors balances the prime exponents across 28 terms. Lean proves how to concatenate walks and repeat closed walks, so it can certify a progression using about $2.89 \times 10^{52}$ columns without writing out its decimal expansion.

## Verify

Use the nested Lean project in this directory. The toolchain is Lean 4.33.1 with a pinned Mathlib revision. After installing Lean via elan, run

```sh
lake update
lake exe cache get
lake build
lake env leanchecker --fresh -v DigitProducts
```

[DigitProducts.lean](DigitProducts.lean) prints the axioms of the three main results. The reported set is `propext`, `Classical.choice` and `Quot.sound`. The proof uses kernel reduction with `decide +kernel`. No external solver or search program is trusted by Lean.

The independent Python checks require no third-party packages. Run them with assertions enabled.

```sh
python3 check/verify.py
python3 check/construct.py
```

The first script reads the two Lean numerals and verifies the nine products. It also checks the integer inequalities on all the carry states and a balanced 183-edge circulation for 28 terms. The second script constructs a separate **697,199-digit** example of 28 terms with a freely chosen difference. Pass a new directory name to save the start and difference as decimal text.

## Reproduce the search

The optional [weights script](search/weights.py) builds the graph from scratch. It finds a linear programming solution, recovers exact rational coefficients from active constraints and checks the scaled integer inequalities. A solution can differ from the smaller coefficients stored in the proof. The [nine-term search](search/find_nine.py) biases the choice of legal columns toward balanced exponents, matches sums from 16 groups of blocks and uses reserved columns to cancel the final differences.

Tested with Python 3.12, NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0. Run the following inside `search/` on a Linux system with g++.

```sh
OPENBLAS_NUM_THREADS=1 python3 weights.py
g++ -std=c++17 -march=native -Ofast -fPIC -shared merge_nine.cpp -o merge_nine.so
OPENBLAS_NUM_THREADS=1 python3 find_nine.py
```

The search for nine outputs the core, stride and length. Floating-point differences may change the search trajectory. Verification of the published results uses fixed data.

Developed by Polymath45 with OpenAI Codex. This is a computer-assisted mathematical result with Lean proofs. No external peer review is claimed.
