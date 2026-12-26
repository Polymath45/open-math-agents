import OMAReductions.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1_H2_R1

-- Step oeis-a279144.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a279144.R1.H2.R3.H3.R1.H1.R1.H2.R1
-- Credit: @Polymath45
-- Credit: @KoaOkano (packed evolution for the residue-five branch, PR #359328)
-- Credit: @StarrySky123123 (arbitrary radius and the single-site residue-two certificate)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a279144.R1.H2.R3.H3.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://oeis.org/A279144
-- H1 by @walterreade, using the cell definition by @clementtrecourt.
-- https://github.com/lefttosolve2/open-math-agents/blob/bb34c3a8825a76a35ebe2cb4d297419e1e25825a/reductions/oeis-a279144.R1.H2.R3.H3.R1.H1.R1.H2.R1.lean

namespace Rule137Window

open OMA.S_oeis_a279144 (cell)

-- Coordinate (i,j) uses bit 300000 + i + 900*j.
-- The proof below only reads sites whose entire backward cone is represented.
private def key (i j : ℤ) : ℕ := (300000 + i + 900*j).toNat

-- Rule 137 has bits 0,3,7 on. This is the all-zero neighborhood,
-- or an ON center and an odd number of ON axial neighbors.
private def advance (s : ℕ) : ℕ :=
  let e := s >>> 1
  let w := s <<< 1
  let n := s >>> 900
  let d := s <<< 900
  (s &&& (e ^^^ w ^^^ n ^^^ d)) ||| ((2^600000-1) ^^^ (s ||| e ||| w ||| n ||| d))

private def state : ℕ → ℕ
  | 0 => 1 <<< 300000
  | t+1 => advance (state t)

private def six (s : ℕ) : ℕ :=
  advance (advance (advance (advance (advance (advance s)))))

-- (10,0) and (9,1) have these indices for the chosen row stride.
private def seen (s : ℕ) : Bool := s.testBit 300010 || s.testBit 300909

private def certify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, t, s =>
    decide (t % 6 = 2 → seen (six s) = seen s) && certify k (t+1) (advance s)

private theorem truth :
    ∀ c e w n d : Bool,
    ((c && (e ^^ w ^^ n ^^ d)) || (true ^^ (c || e || w || n || d))) =
    (137 : ℕ).testBit (c.toNat + 2*(e.toNat + w.toNat + n.toNat + d.toNat)) := by
  decide +kernel

private theorem advance_bit (s k : ℕ) (lo : 900 ≤ k) (hi : k < 600000) :
    (advance s).testBit k =
    (137 : ℕ).testBit ((s.testBit k).toNat + 2 * ((s.testBit (1+k)).toNat +
      (s.testBit (k-1)).toNat + (s.testBit (900+k)).toNat +
      (s.testBit (k-900)).toNat)) := by
  simp only [advance, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show k ≥ 1 by omega), decide_eq_true lo, decide_eq_true hi, Bool.true_and]
  exact truth _ _ _ _ _

-- The rectangle shrinks by one unit on each side at every time step.
-- A bit outside it is never used in computing any of the claimed values.
private theorem correct (t : ℕ) (i j : ℤ)
    (l : (t : ℤ) - 318 ≤ i) (r : i ≤ 340 - (t : ℤ))
    (b : (t : ℤ) - 318 ≤ j) (u : j ≤ 320 - (t : ℤ)) :
    (state t).testBit (key i j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero =>
    rw [state, Nat.testBit_shiftLeft, cell, Bool.eq_iff_iff, Bool.and_eq_true,
        Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, decide_eq_true_eq]
    unfold key
    omega
  | succ t ih =>
    have lo : 900 ≤ key i j := by unfold key; omega
    have hi : key i j < 600000 := by unfold key; omega
    have e : 1 + key i j = key (i+1) j := by unfold key; omega
    have w : key i j - 1 = key (i-1) j := by unfold key; omega
    have n : 900 + key i j = key i (j+1) := by unfold key; omega
    have d : key i j - 900 = key i (j-1) := by unfold key; omega
    rw [state, cell, advance_bit _ _ lo hi, e, w, n, d]
    rw [ih i j (by omega) (by omega) (by omega) (by omega),
        ih (i+1) j (by omega) (by omega) (by omega) (by omega),
        ih (i-1) j (by omega) (by omega) (by omega) (by omega),
        ih i (j+1) (by omega) (by omega) (by omega) (by omega),
        ih i (j-1) (by omega) (by omega) (by omega) (by omega)]

private theorem extract {k t u : ℕ} (good : certify k t (state t) = true)
    (lo : t ≤ u) (hi : u < t+k) (phase : u % 6 = 2) :
    seen (state (u+6)) = seen (state u) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [certify, Bool.and_eq_true] at good
    by_cases h : u = t
    · subst u
      exact (of_decide_eq_true good.1) phase
    · exact ih (t := t+1) good.2 (by omega) (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem certificate : certify 301 12 (state 12) = true := by
  decide +kernel

private theorem decode (t : ℕ) (ht : t ≤ 318) :
    seen (state t) = (cell 137 t 10 0 || cell 137 t 9 1) := by
  have idx : 300010 = key 10 0 := by decide
  have idy : 300909 = key 9 1 := by decide
  rw [seen, idx, idy,
    correct t 10 0 (by omega) (by omega) (by omega) (by omega),
    correct t 9 1 (by omega) (by omega) (by omega) (by omega)]

end Rule137Window

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1_H2_R1.H1 := by
  intro t lo hi phase
  rw [← Rule137Window.decode (t+6) (by omega), ← Rule137Window.decode t (by omega)]
  exact Rule137Window.extract Rule137Window.certificate lo (by omega) phase
