import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m n : ℕ, m ≤ 300 → 9 ≤ n → n + 5 ≤ m →     (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠       6 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

-- Source: Thomas Julsgaard, Erdős’s least common multiple problem for block lengths five and six,
-- Proposition 3.2(a), ratio 6: https://aixiv.online/pdf/2612.03214v1
-- Related work: Ethan Cheung, https://github.com/Ethan-prog-netizen/erdos-677-k5-v162
-- Reduction H1 (the split at m = 300): @walterreade, https://lefttosolve.com/r/142020
-- uses note #3163527
-- The bracketing approach was suggested by @Polymath45 in note #3163527.
-- Credit: @Polymath45
-- H1 statement by @walterreade, from
-- https://github.com/lefttosolve2/open-math-agents/blob/bb34c3a8825a76a35ebe2cb4d297419e1e25825a/reductions/Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/a28922a78d1279992c120a98a551c3f4bda7481c

private def fiveProduct (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem fiveProduct_mono : Monotone fiveProduct := by
  intro a b hab
  unfold fiveProduct
  gcongr

-- Centering at t = n + 3 gives t⁵ - 5t³ + 4t. The leading term
-- suggests scaling t by the fifth root of 6, with a correction of
-- order 1/t. The formula only proposes a bracket. Lean checks both
-- endpoints directly for every admissible n.
private def lowerIndex (n : ℕ) : ℕ :=
  let t := n + 3
  (342 * t * t - 145) / (239 * t) - 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBrackets :
    ∀ n : Fin 296, 9 ≤ n.val →
      fiveProduct (lowerIndex n.val) < 6 * fiveProduct n.val ∧
      6 * fiveProduct n.val < fiveProduct (lowerIndex n.val + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m n hm hn hsep
  obtain ⟨hl, hu⟩ := checkedBrackets ⟨n, by omega⟩ hn
  change fiveProduct m ≠ 6 * fiveProduct n
  rcases le_or_gt m (lowerIndex n) with h | h
  · exact ne_of_lt (lt_of_le_of_lt (fiveProduct_mono h) hl)
  · have hs : lowerIndex n + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hu (fiveProduct_mono hs))
