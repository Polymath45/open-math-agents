import OMAReductions.R_oeis_a279141_R1_H1_R2_H2_R1_H2_R1

-- Step oeis-a279141.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a279141.R1.H1.R2.H2.R1.H2.R1
-- Credit: @Polymath45
-- H1 by @walterreade, using the cell definition by @clementtrecourt.
-- https://github.com/lefttosolve2/open-math-agents/blob/bb34c3a8825a76a35ebe2cb4d297419e1e25825a/reductions/oeis-a279141.R1.H1.R2.H2.R1.H2.R1.lean

namespace Rule137Window

open OMA.S_oeis_a279141 (cell)

-- Coordinate (i,j) uses bit 280000 + i + 900*j.
-- The proof below only reads sites whose entire backward cone is represented.
private def key (i j : ℤ) : ℕ := (280000 + i + 900*j).toNat

-- Rule 137 has bits 0,3,7 on. This is the all-zero neighborhood,
-- or an ON center and an odd number of ON axial neighbors.
private def advance (s : ℕ) : ℕ :=
  let e := s >>> 1
  let w := s <<< 1
  let n := s >>> 900
  let d := s <<< 900
  (s &&& (e ^^^ w ^^^ n ^^^ d)) ||| ((2^560000-1) ^^^ (s ||| e ||| w ||| n ||| d))

private def state : ℕ → ℕ
  | 0 => 1 <<< 280000
  | t+1 => advance (state t)

-- At j=4 and 0 ≤ i ≤ t-15 the index runs from 283600 through 283600+t-15.
private def readRow (t s : ℕ) : ℕ := (s >>> 283600) % (2^(t-14))

private def certify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, t, s =>
    decide (readRow t (advance (advance s)) = readRow t s) &&
      certify k (t+1) (advance s)

private theorem truth :
    ∀ c e w n d : Bool,
    ((c && (e ^^ w ^^ n ^^ d)) || (true ^^ (c || e || w || n || d))) =
    (137 : ℕ).testBit (c.toNat + 2*(e.toNat + w.toNat + n.toNat + d.toNat)) := by
  decide +kernel

private theorem advance_bit (s k : ℕ) (lo : 900 ≤ k) (hi : k < 560000) :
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
    (l : (t : ℤ) - 302 ≤ i) (r : i ≤ 587 - (t : ℤ))
    (b : (t : ℤ) - 302 ≤ j) (u : j ≤ 306 - (t : ℤ)) :
    (state t).testBit (key i j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero =>
    rw [state, Nat.testBit_shiftLeft, cell, Bool.eq_iff_iff, Bool.and_eq_true,
        Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, decide_eq_true_eq]
    unfold key
    omega
  | succ t ih =>
    have lo : 900 ≤ key i j := by unfold key; omega
    have hi : key i j < 560000 := by unfold key; omega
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

private theorem obtain_row {k t u : ℕ} (good : certify k t (state t) = true)
    (lo : t ≤ u) (hi : u < t+k) : readRow u (state (u+2)) = readRow u (state u) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [certify, Bool.and_eq_true] at good
    by_cases h : u = t
    · subst u
      exact of_decide_eq_true good.1
    · exact ih (t := t+1) good.2 (by omega) (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem certificate : certify 276 25 (state 25) = true := by
  decide +kernel

theorem periodic (t x : ℕ) (ht : t ≤ 300) (lt : 25 ≤ t) (hx : x+15 ≤ t) :
    cell 137 (t+2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4 := by
  have row := obtain_row certificate lt (by omega)
  have bits := congrArg (fun s : ℕ => s.testBit x) row
  have width : x < t-14 := by omega
  have addr : 283600+x = key (x : ℤ) 4 := by unfold key; omega
  simp only [readRow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true width, Bool.true_and, addr] at bits
  rw [correct (t+2) x 4 (by omega) (by omega) (by omega) (by omega),
      correct t x 4 (by omega) (by omega) (by omega) (by omega)] at bits
  exact bits

end Rule137Window

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro t x ht lt _ hx
  exact Rule137Window.periodic t x ht lt hx
