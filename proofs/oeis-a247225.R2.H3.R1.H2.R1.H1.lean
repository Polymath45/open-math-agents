import OMAReductions.R_oeis_a247225_R2_H3_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/oeis-a247225.R2.H3.R1.H2.R1.H1.lean
/-!
For Shevelev's sequence https://oeis.org/A247225, compute each greedy
choice directly using the least eligible bit. Independent checks of
primality, divisibility and minimality justify each step. This replaces
the previous proof's table of proposed factorizations derived from
Peter J. C. Moses's https://oeis.org/A247225/b247225.txt.

This is the finite comparison from @walterreade's https://lefttosolve.com/r/132829,
following @science-prince's PR #300643 and @perturbedmuffin's PR #143857.
See also @perturbedmuffin's note 631381 on https://lefttosolve.com/p/oeis-a247225
and @Aeronix-Liu's note 1736652 on https://lefttosolve.com/p/oeis-a247225.R2.H3.
Here the comparison applies to all unused odd composites, including those
that need not share any divisor with the anchor.

A stripe for p has a bit at each multiple of p. Combining the stripes
of the prime factors gives all numbers sharing a factor with a term.
-/
namespace Frontier247225
open OMA.S_oeis_a247225 (terms)

private def oddMask : ℕ := 0x208a2828a2a8a0a28aa28aaaa0aa8a22a22a2aa208a8a2282a82a8a88a8a228a2a2882a8a2aa8822aa8aa08a0a28a2a828822aa2aa082a828a228a0aa0a22aa88208a8a22822828a208a0a208200

private def smallPrime (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.beq (Nat.gcd m (Nat.factorial m.sqrt)) 1

private def stripe (p : ℕ) : ℕ := (2^(p * (5000/p + 1)) - 1) / (2^p - 1)

private def flags : List ℕ → ℕ
  | [] => 0
  | p :: t => stripe p ||| flags t

private def subsetBits (a b : ℕ) : Bool := Nat.beq (a &&& b) a

/-- Generate a proposed factorization, checked separately. -/
private def trial : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | t+1, m, d =>
    if m ≤ 1 then []
    else if m < d*d then [m]
    else if m%d = 0 then d :: trial t (m/d) d
    else trial t m (d+1)

private def pick (s : ℕ) (a b c : List ℕ) : List ℕ :=
  let x := flags a &&& (2^5000 - 1)
  let z := x ^^^ (x &&& (s ||| flags b ||| flags c))
  trial 85 (z &&& (2^5000 - z)).log2 2

private def valid (k seen : ℕ) (a b c : List ℕ) (m : ℕ) : Bool :=
  let low := 2^m - 1
  ((a.all smallPrime && b.all smallPrime) && c.all smallPrime) &&
    decide (0 < m ∧ m ≤ 5000 ∧ seen.testBit m = false ∧
      1 < Nat.gcd m a.prod ∧ Nat.gcd m (c.prod * b.prod) = 1) &&
    subsetBits (flags a &&& low) (seen ||| flags b ||| flags c) &&
    (decide (k < 24 ∨ k%3 ≠ 0) ||
      (decide (m ≤ 622 ∧ m%2 = 0) && subsetBits (oddMask &&& low) seen))

private def check : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, k, s, a, b, c =>
    let d := pick s a b c
    valid k s a b c d.prod && check n (k+1) (s ||| 2^d.prod) b c d

private theorem smallPrime_ok {m : ℕ} (h : smallPrime m = true) : m.Prime := by
  rw [smallPrime, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro k hk hs hd
  have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hs)
  rw [h.2, Nat.dvd_one] at div
  omega

private theorem geom_bits {p : ℕ} (hp : 0 < p) (n m : ℕ) (hm : m < p*n) :
    (∑ j ∈ Finset.range n, ((2:ℕ)^p)^j).testBit m = true ↔ p ∣ m := by
  induction n generalizing m with
  | zero => simp at hm
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _
      (Nat.one_lt_pow hp.ne' (by decide : 1 < (2:ℕ)))]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hd
        by_contra h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
        omega
    · rw [Nat.mul_succ] at hm
      rw [ih (m-p) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl p)]

private theorem stripe_iff {p m : ℕ} (hp : 0 < p) (hm : m < 5000) :
    (stripe p).testBit m = true ↔ p ∣ m := by
  have h : 1 < (2:ℕ)^p := Nat.one_lt_pow hp.ne' (by decide)
  rw [stripe, Nat.pow_mul, ← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]
  apply geom_bits hp
  have d := Nat.mod_add_div 5000 p
  have r := Nat.mod_lt 5000 hp
  rw [Nat.mul_succ]
  omega

private theorem flags_iff {l : List ℕ} (hl : l.all smallPrime = true)
    {m : ℕ} (hm : m < 5000) :
    (flags l).testBit m = true ↔ ∃ p ∈ l, p ∣ m := by
  induction l with
  | nil => simp [flags]
  | cons p t ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    rw [flags, Nat.testBit_or, Bool.or_eq_true, stripe_iff (smallPrime_ok hl.1).pos hm,
      ih hl.2]
    simp

private theorem flag_gcd {l : List ℕ} (hl : l.all smallPrime = true)
    {m : ℕ} (h₀ : 0 < m) (hm : m < 5000) :
    (flags l).testBit m = true ↔ 1 < Nat.gcd m l.prod := by
  rw [flags_iff hl hm]
  have primes := List.all_eq_true.mp hl
  constructor
  · rintro ⟨p, h, hd⟩
    have d := Nat.dvd_gcd hd (List.dvd_prod h)
    exact (smallPrime_ok (primes p h)).one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h₀) d)
  · intro hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
    obtain ⟨q, hq, hdiv⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp
      (dvd_trans hd (Nat.gcd_dvd_right _ _))
    have he := (Nat.prime_dvd_prime_iff_eq hp (smallPrime_ok (primes q hq))).mp hdiv
    exact ⟨p, he.symm ▸ hq, dvd_trans hd (Nat.gcd_dvd_left _ _)⟩

private theorem subset_at {a b i : ℕ} (h : subsetBits a b = true)
    (ha : a.testBit i = true) : b.testBit i = true := by
  rw [subsetBits, Nat.beq_eq] at h
  have he := congrArg (fun n : ℕ => n.testBit i) h
  simpa [ha] using he

private theorem odd_covered {o : ℕ} (ho : Odd o) (ho₁ : 1 < o) (ho₂ : o < 622)
    (hn : ¬o.Prime) : oddMask.testBit o = true := by
  have checked : (List.range 622).all (fun i =>
      decide (i ≤ 1 ∨ i%2 ≠ 1) || smallPrime i || oddMask.testBit i) = true := by
    decide +kernel
  have h := List.all_eq_true.mp checked o (List.mem_range.mpr ho₂)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (fun bad =>
    hn (smallPrime_ok (bad.resolve_left (by rw [Nat.odd_iff] at ho; omega))))

private def Aligned (k s : ℕ) (a b c : List ℕ) : Prop :=
  (terms k).getD 0 0 = c.prod ∧
  (terms k).getD 1 0 = b.prod ∧
  (terms k).getD 2 0 = a.prod ∧
  ∀ i, s.testBit i = true ↔ i ∈ terms k

private def Comparison (k : ℕ) : Prop :=
  24 ≤ k → k%3 = 0 → ∀ o : ℕ, Odd o → 1 < o → ¬o.Prime → o ∉ terms k →
    ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ terms k ∧
      Nat.Coprime e ((terms k).getD 0 0 * (terms k).getD 1 0)

private theorem initial : Aligned 0 46 [2] [3] [5] := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i
  change ((2^5 ||| 2^3 ||| 2^2 ||| (2:ℕ)^1)).testBit i = true ↔ i ∈ [5,3,2,1]
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_assoc, or_false, eq_comm (a := i)]

private theorem advance {k s : ℕ} {a b c d : List ℕ} (ha : Aligned k s a b c)
    (h : valid k s a b c d.prod = true) :
    Aligned (k+1) (s ||| 2^d.prod) b c d ∧ Comparison k := by
  obtain ⟨hc, hb, ha, used⟩ := ha
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨pa,pb⟩,pc⟩,hm₀,hm₁,free,g,hcpr⟩,checked⟩,edge⟩ := h
  let m := d.prod
  have unseen : m ∉ terms k := fun hmem => Bool.noConfusion ((used m).mpr hmem |>.symm.trans free)
  have admissible : 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m ((terms k).getD 2 0) ∧
      Nat.gcd m ((terms k).getD 0 0 * (terms k).getD 1 0) = 1 := by
    rw [ha,hb,hc]
    exact ⟨hm₀,unseen,g,hcpr⟩
  have eq : OMA.S_oeis_a247225.next (terms k) = m := by
    unfold OMA.S_oeis_a247225.next
    refine le_antisymm (Nat.sInf_le admissible) (le_csInf ⟨m,admissible⟩ ?_)
    rintro i ⟨hi,hu,hd,hb'⟩
    by_contra! hlt
    have hcap : i < 5000 := lt_of_lt_of_le hlt hm₁
    rw [ha] at hd
    rw [hc, hb] at hb'
    have flag := (flag_gcd pa hi hcap).2 hd
    have incl := subset_at (i := i) checked (by
      rw [Nat.testBit_and, flag, Nat.testBit_two_pow_sub_one, decide_eq_true hlt]
      rfl)
    simp only [Nat.testBit_or, Bool.or_eq_true] at incl
    have hc' := Nat.coprime_mul_iff_right.mp (Nat.coprime_iff_gcd_eq_one.mpr hb')
    rcases incl with (hused|hblocked)|hblocked
    · exact hu ((used i).mp hused)
    · exact ((flag_gcd pb hi hcap).mp hblocked).ne' hc'.2.gcd_eq_one
    · exact ((flag_gcd pc hi hcap).mp hblocked).ne' hc'.1.gcd_eq_one
  constructor
  · unfold Aligned
    rw [terms, eq]
    refine ⟨rfl, hc, hb, ?_⟩
    intro i
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      used, List.mem_cons, or_comm, eq_comm (a := i)]
  · intro h24 h3 o odd gt composite absent
    obtain ⟨⟨hl, he⟩, hodd⟩ := edge.resolve_left (by omega)
    refine ⟨m, hm₀, Nat.even_iff.mpr he, ?_, unseen, admissible.2.2.2⟩
    by_contra! hle
    have hlt : o < m := by
      rw [Nat.odd_iff] at odd
      change m % 2 = 0 at he
      omega
    have mark := odd_covered odd gt (lt_of_lt_of_le hlt hl) composite
    apply absent
    apply (used o).mp
    exact subset_at hodd (by
      rw [Nat.testBit_and, mark, Nat.testBit_two_pow_sub_one, decide_eq_true hlt]
      rfl)

private theorem sound {n k s : ℕ} {a b c : List ℕ}
    (ha : Aligned k s a b c) (h : check n k s a b c = true)
    (i : ℕ) (h₀ : k ≤ i) (h₁ : i < k+n) : Comparison i := by
  induction n generalizing k s a b c with
  | zero => omega
  | succ n ih =>
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨nextState, comparison⟩ := advance (d := pick s a b c) ha h.1
    by_cases eq : k = i
    · exact eq ▸ comparison
    · exact ih nextState h.2 (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem transcript : check 925 0 46 [2] [3] [5] = true := by decide +kernel

end Frontier247225
open Frontier247225

theorem OMA.solution : OMA.R_oeis_a247225_R2_H3_R1_H2_R1.H1 := by
  intro r lo hi _l _even
  exact sound initial transcript (3*r) (by omega) (by omega) (by omega) (by omega)
