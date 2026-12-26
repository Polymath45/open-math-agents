import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ m n : ℕ, m ≤ 300 → 18 ≤ n → n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →     (n + 3) % 2 = 1 → (m + 3) % 2 = 1 →     (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠       3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

-- Source: Thomas Julsgaard, https://aixiv.online/pdf/2612.03214v1, Proposition 6.2.
-- uses note #3163668
-- uses note #3163705
-- 挟み撃ちの方針は @Polymath45 のノートによる。
-- Credit: @Polymath45
-- H1 statement by @walterreade, from
-- https://github.com/lefttosolve2/open-math-agents/blob/bb34c3a8825a76a35ebe2cb4d297419e1e25825a/reductions/Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1.lean
-- Source: https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/d8cf3f36be91cf16ba59148c21b2bb78f0494693

private def fiveProduct (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem fiveProduct_mono : Monotone fiveProduct := by
  intro a b hab
  unfold fiveProduct
  gcongr

-- Centering at t = n + 3 gives t⁵ - 5t³ + 4t. The leading term
-- suggests scaling t by the fifth root of 3, with a correction of
-- order 1/t. The formula only proposes a bracket. Lean checks both
-- endpoints directly for every admissible n.
private def lowerIndex (n : ℕ) : ℕ :=
  let t := n + 3
  (365 * t * t - 146) / (293 * t) - 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBrackets :
    ∀ n : Fin 296, 18 ≤ n.val →
      fiveProduct (lowerIndex n.val) < 3 * fiveProduct n.val ∧
      3 * fiveProduct n.val < fiveProduct (lowerIndex n.val + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro m n hm hn hsep _ _ _ _
  obtain ⟨hl, hu⟩ := checkedBrackets ⟨n, by omega⟩ hn
  change fiveProduct m ≠ 3 * fiveProduct n
  rcases le_or_gt m (lowerIndex n) with h | h
  · exact ne_of_lt (lt_of_le_of_lt (fiveProduct_mono h) hl)
  · have hs : lowerIndex n + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hu (fiveProduct_mono hs))
