import OMAStatements.S_mo_453962
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

-- Source: https://mathoverflow.net/questions/453962
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-453962.lean
/-!
A positive limiting average forces a visit to any prescribed nonempty
open set in every sufficiently late interval (T, cT), for each c > 1.
Pick c near 1. By continuity, a visit near one lattice prevents a visit
near another lattice during the next such interval.
-/

open Filter MeasureTheory Set Topology
open scoped MatrixGroups

namespace OMA.S_mo_453962

private instance : IsClosed (integerSubgroup : Set RealSL2) := by
  exact Real.isClosedEmbedding_intCast.specialLinearGroup_map.isClosed_range

private instance : LocallyCompactSpace RealSL2 := by
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private instance : SecondCountableTopology RealSL2 := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

private theorem distinct_lattices : ∃ x y : LatticeSpace, x ≠ y := by
  refine ⟨QuotientGroup.mk (1 : RealSL2), QuotientGroup.mk (realDiagonal 2 (by norm_num)), ?_⟩
  intro h
  have hmem : realDiagonal 2 (by norm_num) ∈ integerSubgroup := by
    simpa using QuotientGroup.eq.mp h
  obtain ⟨g, hg⟩ := hmem
  have he := congrArg (fun A : RealSL2 => A (1 : Fin 2) (1 : Fin 2)) hg
  change ((g 1 1 : ℤ) : ℝ) = (2 : ℝ)⁻¹ at he
  have hpos : 0 < g 1 1 := by
    exact_mod_cast (show (0 : ℝ) < (g 1 1 : ℤ) by rw [he]; norm_num)
  have hge : (1 : ℤ) ≤ g 1 1 := by omega
  have hge' : (1 : ℝ) ≤ (g 1 1 : ℤ) := by exact_mod_cast hge
  rw [he] at hge'
  norm_num at hge'

private theorem powerDiagonal_one (a : ℝ) : powerDiagonal a 1 = 1 := by
  apply Subtype.ext
  change Matrix.diagonal ![Real.exp (Real.log 1 * a), (Real.exp (Real.log 1 * a))⁻¹] = 1
  simp only [Real.log_one, zero_mul, Real.exp_zero, inv_one]
  convert Matrix.diagonal_one (n := Fin 2) (α := ℝ) using 1
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem powerDiagonal_mul (a : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    powerDiagonal a (s * t) = powerDiagonal a s * powerDiagonal a t := by
  apply Subtype.ext
  change Matrix.diagonal ![Real.exp (Real.log (s * t) * a),
      (Real.exp (Real.log (s * t) * a))⁻¹] =
    Matrix.diagonal ![Real.exp (Real.log s * a), (Real.exp (Real.log s * a))⁻¹] *
      Matrix.diagonal ![Real.exp (Real.log t * a), (Real.exp (Real.log t * a))⁻¹]
  rw [Real.log_mul hs.ne' ht.ne', add_mul, Real.exp_add, mul_inv, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem continuousOn_powerDiagonal (a : ℝ) :
    ContinuousOn (powerDiagonal a) (Ioi 0) := by
  have he : ContinuousOn (fun t : ℝ => Real.exp (Real.log t * a)) (Ioi 0) :=
    ((Real.continuousOn_log.mono fun _ h => (mem_Ioi.mp h).ne').mul_const a).rexp
  apply (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr
  change ContinuousOn (fun t : ℝ =>
    Matrix.diagonal ![Real.exp (Real.log t * a), (Real.exp (Real.log t * a))⁻¹]) (Ioi 0)
  apply continuous_id.matrix_diagonal.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact he
  · exact he.inv₀ (fun t _ => (Real.exp_pos (Real.log t * a)).ne')

private theorem positive_window (F : ℝ → ℝ) {c m : ℝ} (hc : 1 < c) (hm : 0 < m)
    (hv : Tendsto (fun T : ℝ => (∫ t in 0..T, F t) / T) atTop (𝓝 m)) :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Ioo T (c * T), F t ≠ 0 := by
  have hcpos := zero_lt_one.trans hc
  let A (T : ℝ) := (∫ t in 0..T, F t) / T
  have hA : Tendsto A atTop (𝓝 m) := hv
  have scale : Tendsto (fun T : ℝ => c * T) atTop atTop := tendsto_id.const_mul_atTop hcpos
  have hB : Tendsto (fun T : ℝ => c * A (c * T) - A T) atTop (𝓝 (c * m - m)) :=
    (tendsto_const_nhds.mul (hA.comp scale)).sub hA
  have hpos : 0 < c * m - m := by
    rw [← sub_one_mul]
    exact mul_pos (sub_pos.mpr hc) hm
  -- Positive averages also certify eventual interval integrability.
  have hi : ∀ᶠ T : ℝ in atTop, IntervalIntegrable F volume 0 T := by
    filter_upwards [hA.eventually_const_lt hm] with T hT
    by_contra bad
    simp [A, intervalIntegral.integral_undef bad] at hT
  filter_upwards [eventually_gt_atTop 0, hi, scale.eventually hi, hB.eventually_const_lt hpos]
    with T hT h0T h0cT hB'
  by_contra! miss
  have hz' : (∫ t in T..c * T, F t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := T) (b := c * T) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr_Ioo_of_le (le_mul_of_one_le_left hT.le hc.le)
      (fun t ht => ?_)
    exact miss t ht
  have eq := intervalIntegral.integral_add_adjacent_intervals h0T (h0T.symm.trans h0cT)
  rw [hz', add_zero] at eq
  have gap : c * A (c * T) - A T = 0 := by
    dsimp [A]
    rw [← eq, ← mul_div_assoc, mul_div_mul_left _ _ hcpos.ne', sub_self]
  exact (ne_of_gt hB') gap

private theorem nearby (a : ℝ) {z : LatticeSpace} {V : Set LatticeSpace}
    (hV : IsOpen V) (hz : z ∈ V) :
    ∃ c : ℝ, 1 < c ∧ ∃ W : Set LatticeSpace, IsOpen W ∧ z ∈ W ∧
      ∀ r ∈ Ico 1 c, ∀ w ∈ W, powerDiagonal a r • w ∈ V := by
  have near : (fun p : RealSL2 × LatticeSpace => p.1 • p.2) ⁻¹' V ∈
      𝓝 ((1 : RealSL2), z) := by
    apply (hV.preimage continuous_smul).mem_nhds
    change (1 : RealSL2) • z ∈ V
    rwa [one_smul]
  obtain ⟨N, W, hN, h1, hW, hzW, hNW⟩ := mem_nhds_prod_iff'.mp near
  have ht : powerDiagonal a ⁻¹' N ∈ 𝓝 (1 : ℝ) := by
    have h := (continuousOn_powerDiagonal a 1 (mem_Ioi.mpr zero_lt_one)).continuousAt
      (Ioi_mem_nhds zero_lt_one)
    apply h.preimage_mem_nhds
    rw [powerDiagonal_one]
    exact hN.mem_nhds h1
  obtain ⟨c, hc, hsmall⟩ := exists_Ico_subset_of_mem_nhds ht (exists_gt 1)
  refine ⟨c, hc, W, hW, hzW, fun r hr w hw => ?_⟩
  exact hNW (show (powerDiagonal a r, w) ∈ N ×ˢ W from ⟨hsmall hr, hw⟩)

private theorem no_pointwise_equidistribution (μ : Measure LatticeSpace)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure RealSL2 LatticeSpace μ]
    (a : ℝ) (x : LatticeSpace) :
    ¬ (∀ f : C(LatticeSpace, ℝ), HasCompactSupport f →
      Tendsto (fun T : ℝ => (∫ t in 0..T, f (powerDiagonal a t • x)) / T)
        atTop (𝓝 (∫ y, f y ∂μ))) := by
  intro hlim
  have : μ.IsOpenPosMeasure :=
    ⟨fun U hU hne =>
      (measure_isOpen_pos_of_smulInvariant_of_ne_zero RealSL2 (NeZero.ne μ) hU hne).ne'⟩
  obtain ⟨y, z, hyz⟩ := distinct_lattices
  obtain ⟨U, V, hU, hV, hy, hz, hUV⟩ := t2_separation hyz
  obtain ⟨c, hc, W, hW, hzW, hNW⟩ := nearby a hV hz
  have visits {P : Set LatticeSpace} (hP : IsOpen P) {w : LatticeSpace} (hw : w ∈ P) :
      ∀ᶠ T : ℝ in atTop, ∃ t ∈ Ioo T (c * T), powerDiagonal a t • x ∈ P := by
    obtain ⟨f, h1f, hfc, hfP, hfr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := w))
        hP (singleton_subset_iff.mpr hw)
    let m := ∫ w, f w ∂μ
    have hm : 0 < m := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := w) f.continuous
        (f.continuous.integrable_of_hasCompactSupport hfc) (fun y => (hfr y).1)
      exact (h1f (mem_singleton w)).trans_ne one_ne_zero
    filter_upwards [positive_window (fun t => f (powerDiagonal a t • x)) hc hm (hlim f hfc)]
      with T h
    obtain ⟨t, ht, hft⟩ := h
    exact ⟨t, ht, hfP (subset_tsupport f hft)⟩

  obtain ⟨L, hL⟩ := eventually_atTop.mp (visits hU hy)
  obtain ⟨T, hT, s, hs, hsW⟩ := ((eventually_gt_atTop (max L 0)).and (visits hW hzW)).exists
  obtain ⟨t, ht, htU⟩ := hL s ((le_max_left _ _).trans (hT.trans hs.1).le)
  have spos := (le_max_right _ _).trans_lt (hT.trans hs.1)
  have hr : t / s ∈ Ico 1 c :=
    ⟨(le_div_iff₀ spos).mpr (by simpa using ht.1.le), (div_lt_iff₀ spos).mpr ht.2⟩
  have htV := hNW _ hr _ hsW
  rw [← mul_smul, ← powerDiagonal_mul a (div_pos (spos.trans ht.1) spos) spos,
    div_mul_cancel₀ _ spos.ne'] at htV
  exact Set.disjoint_left.mp hUV htU htV

end OMA.S_mo_453962

theorem OMA.solution : type_of% @OMA.S_mo_453962.main := by
  intro μ _ _ a _ h
  obtain ⟨x, hx⟩ := h.exists
  exact OMA.S_mo_453962.no_pointwise_equidistribution μ a x hx
