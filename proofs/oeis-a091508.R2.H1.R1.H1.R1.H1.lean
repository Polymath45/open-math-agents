import OMAReductions.R_oeis_a091508_R2_H1_R1_H1_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A091508 (corrected recurrence, offset 1)

-- Step oeis-a091508.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a091508.R2.H1.R1.H1.R1
-- Credit: @Polymath45
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 → (∃ j : ℕ, b n j ≤ j+1) →     ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ i ≥ N, b n i = C

-- Benoit Cloitre's A091508. Sam Chapman reported numerical verification far
-- beyond these 300 seeds in the OEIS comments. We recompute the finite hits.
-- Source: https://oeis.org/A091508
-- The two-step recurrence even_returns by @William7743 is in the imported
-- reduction, with next_hit as its induction step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bb34c3a8825a76a35ebe2cb4d297419e1e25825a/reductions/oeis-a091508.R2.H1.R1.lean (via LTS Wiki)

open OMA.S_oeis_a091508

namespace A091508Return

/-- Test a trajectory for a visit to one in at most k more updates. -/
private def hits : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 1
  | k+1, j, x =>
    if x = 1 then true else
    let g := Nat.gcd (j+2) x
    hits k (j+1) (if g = 1 then x + (j+2) else x / g)

private theorem sound (k n j : ℕ) (ok : hits k j (b n j) = true) :
    ∃ i, b n i = 1 := by
  induction k generalizing j with
  | zero => exact ⟨j, by simpa [hits] using ok⟩
  | succ k ih =>
    by_cases one : b n j = 1
    · exact ⟨j, one⟩
    apply ih (j+1)
    rw [b]
    simpa only [hits, if_neg one] using ok

set_option maxRecDepth 1024 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ m : Fin 300, hits 135 0 (m.val+1) = true := by
  decide +kernel

theorem reaches (n : ℕ) (hn : 0 < n) (le : n ≤ 300) : ∃ j, b n j = 1 := by
  apply sound 135 n 0
  have ok := table ⟨n-1, by omega⟩
  change hits 135 0 (n-1+1) = true at ok
  rw [Nat.sub_add_cancel hn] at ok
  exact ok

end A091508Return

theorem OMA.solution : OMA.R_oeis_a091508_R2_H1_R1_H1_R1.H1 := by
  intro n hn le _
  obtain ⟨j, hit⟩ := A091508Return.reaches n hn le
  refine ⟨1, by decide, fun N => ⟨j + 2 * N, by omega, ?_⟩⟩
  exact OMA.R_oeis_a091508_R2_H1_R1.even_returns hit N
