import OMAStatements.S_mo_454335
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Lp.lpSpace

open scoped ENNReal

namespace OMA.S_mo_454335

variable {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem bounded_family {ι : Type*} (f : ι → StrongDual 𝕜 X) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ‖f i‖ ≤ C) :
    ∃ T : X →L[𝕜] lp (fun _ : ι => 𝕜) ∞,
      (∀ x i, T x i = f i x) ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have hp (x : X) (i : ι) : ‖f i x‖ ≤ C * ‖x‖ :=
    ((f i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg x))
  let T : X →ₗ[𝕜] lp (fun _ : ι => 𝕜) ∞ :=
    { toFun := fun x => ⟨fun i => f i x, by
        change Memℓp (fun i => f i x) ∞
        apply memℓp_infty
        refine ⟨C * ‖x‖, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hp x i⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (f i) x y)
      map_smul' := fun c x => lp.ext (funext fun i => map_smul (f i) c x) }
  have hT (x : X) : ‖T x‖ ≤ C * ‖x‖ :=
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) (hp x)
  exact ⟨T.mkContinuous C hT, fun _ _ => rfl, hT⟩

theorem exists_embedding (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    Nonempty (X →ₗᵢ[𝕜] lp (fun _ : {f : StrongDual 𝕜 X // ‖f‖ ≤ 1} => 𝕜) ∞) := by
  obtain ⟨T, he, hT⟩ := bounded_family
    (fun i : {f : StrongDual 𝕜 X // ‖f‖ ≤ 1} => i.val) zero_le_one (fun i => i.property)
  refine ⟨{ toLinearMap := T.toLinearMap, norm_map' := ?_ }⟩
  intro x
  change ‖T x‖ = ‖x‖
  refine le_antisymm (by simpa only [one_mul] using hT x) ?_
  obtain ⟨f, hf, hx⟩ := exists_dual_vector'' 𝕜 x
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (T x) ⟨f, hf⟩
  rw [he] at h
  change ‖f x‖ ≤ ‖T x‖ at h
  simpa only [hx, norm_algebraMap', norm_norm] using h

theorem extend_lp {ι : Type*} (A : Submodule 𝕜 X)
    (h : A →L[𝕜] lp (fun _ : ι => 𝕜) ∞) :
    ∃ g : X →L[𝕜] lp (fun _ : ι => 𝕜) ∞, ∀ x : A, g x = h x := by
  let f : ι → StrongDual 𝕜 A :=
    fun i => (lp.evalCLM 𝕜 (fun _ : ι => 𝕜) ∞ i).comp h
  have hbound (i : ι) : ‖f i‖ ≤ ‖h‖ := by
    apply (f i).opNorm_le_bound (norm_nonneg h)
    intro x
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (h x) i).trans (h.le_opNorm x)
  choose F hF hn using fun i => exists_extension_norm_eq A (f i)
  obtain ⟨g, hg, _⟩ := bounded_family F (norm_nonneg h) (fun i => (hn i).le.trans (hbound i))
  refine ⟨g, fun x => lp.ext (funext fun i => ?_)⟩
  exact (hg x i).trans (hF i x)

end OMA.S_mo_454335

namespace OMA.S_mo_454335

variable {𝕜 : Type} [RCLike 𝕜] {X E D : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]

/-- Pull an operator with range in the embedded copy back to X. -/
theorem pull_back (j : X →ₗᵢ[𝕜] E) (u : D →L[𝕜] E)
    (hu : ∀ d : D, u d ∈ Set.range j) :
    ∃ v : D →L[𝕜] X, ∀ d : D, j (v d) = u d := by
  let w := u.codRestrict j.toLinearMap.range hu
  refine ⟨j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp w, ?_⟩
  intro d
  exact congrArg Subtype.val (j.equivRange.apply_symm_apply (w d))

/-- Transport across an isometry and extend in the ambient space. -/
theorem ambient_extension {ι : Type*} (i : D →ₗᵢ[𝕜] lp (fun _ : ι => 𝕜) ∞)
    (h : D →L[𝕜] lp (fun _ : ι => 𝕜) ∞) :
    ∃ F : lp (fun _ : ι => 𝕜) ∞ →L[𝕜] lp (fun _ : ι => 𝕜) ∞,
      ∀ d : D, F (i d) = h d := by
  obtain ⟨F, hF⟩ := extend_lp i.toLinearMap.range
    (h.comp i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨F, fun d => ?_⟩
  exact (hF (i.equivRange d)).trans (congrArg h (i.equivRange.symm_apply_apply d))

/-- The part of T already mapping the copy into itself prescribes the
restriction to a closed subspace. Extend this restriction, then subtract. -/
theorem splitting_of_extensible [CompleteSpace X] (j : X →ₗᵢ[𝕜] Ambient 𝕜 X)
    (he : Extensible 𝕜 X) : Splitting j := by
  intro T
  let u := T.comp j.toContinuousLinearMap
  let A := j.toLinearMap.range.comap u.toLinearMap
  have hc : IsClosed (A : Set X) :=
    j.isometry.isClosedEmbedding.isClosed_range.preimage u.continuous
  obtain ⟨h, hh⟩ := pull_back j (u.comp A.subtypeL) (fun a => a.property)
  obtain ⟨f, hf⟩ := he A hc h
  obtain ⟨F, hF⟩ := ambient_extension j (j.toContinuousLinearMap.comp f)
  change ∀ x : X, F (j x) = j (f x) at hF
  refine ⟨F, T - F, (add_sub_cancel F T).symm, fun x => ⟨f x, (hF x).symm⟩, ?_⟩
  intro x y hxy
  change T (j x) - F (j x) = j y at hxy
  have ha : x ∈ A := by
    refine ⟨f x + y, ?_⟩
    change j (f x + y) = T (j x)
    rw [map_add, ← hF, ← sub_eq_iff_eq_add'.mp hxy]
  have hfix : F (j x) = T (j x) :=
    (hF x).trans ((congrArg j (hf ⟨x, ha⟩)).trans (hh ⟨x, ha⟩))
  apply j.injective
  rw [← hxy, hfix, sub_self, map_zero]

/-- The transverse part vanishes wherever the full operator returns
to the copy. This recovers any prescribed operator on a subspace. -/
theorem extensible_of_splitting (j : X →ₗᵢ[𝕜] Ambient 𝕜 X)
    (hs : Splitting j) : Extensible 𝕜 X := by
  intro A _ h
  obtain ⟨T, hT⟩ := ambient_extension (j.comp A.subtypeₗᵢ) (j.toContinuousLinearMap.comp h)
  obtain ⟨F, G, hsum, hF, hG⟩ := hs T
  obtain ⟨f, hf⟩ := pull_back j (F.comp j.toContinuousLinearMap) hF
  change ∀ x : X, j (f x) = F (j x) at hf
  refine ⟨f, fun a => ?_⟩
  have ha : T (j a) = j (h a) := hT a
  have hz : h a - f a = 0 := by
    apply hG a
    rw [map_sub, hf, ← ha, hsum, add_apply, add_sub_cancel_left]
  exact (sub_eq_zero.mp hz).symm

end OMA.S_mo_454335

open OMA.S_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro 𝕜 _ X _ _ _
  exact ⟨exists_embedding 𝕜 X, fun j => ⟨splitting_of_extensible j, extensible_of_splitting j⟩⟩
