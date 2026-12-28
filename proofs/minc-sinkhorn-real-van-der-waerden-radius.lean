import OMAStatements.S_minc_sinkhorn_real_van_der_waerden_radius

namespace OMA.S_minc_sinkhorn_real_van_der_waerden_radius

theorem permanent_uniform (n : ℕ) :
    (Matrix.of fun _ _ : Fin n => 1 / (n : ℝ)).permanent = center n := by
  simp [Matrix.permanent, Fintype.card_perm, center, div_eq_mul_inv]

theorem bad_exists (n : ℕ) (hn : 5 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      Good A ∧ distSq A ≤ (10 * (n : ℝ)) ^ 2 ∧ A.permanent < center n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) +
      ((if i = b then 1 else 0) - (if i = c then 1 else 0)) *
        ((if a = j then 1 else 0) - (if b = j then 1 else 0))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  refine ⟨A, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp [A, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  · intro j
    simp [A, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  · have hu : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hn0).mpr (by simpa using hn1)
    have hlu : (0 : ℝ) ≤ 1 / n := by positivity
    have hentry (i j : Fin n) : (A i j - 1 / (n : ℝ)) ^ 2 ≤ 100 := by
      have hlim : -2 ≤ A i j ∧ A i j ≤ 2 := by
        simp only [A, Matrix.of_apply]
        split_ifs <;> norm_num
      nlinarith [hlim.1, hlim.2]
    calc
      distSq A ≤ ∑ _i : Fin n, ∑ _j : Fin n, (100 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by simp; ring
  · have hz : A.permanent = 0 := by
      rw [← Matrix.permanent_transpose, Matrix.permanent]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h : σ a = a
      · have hb : σ b ≠ a := fun hx => hab (σ.injective (h.trans hx.symm))
        refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
        simp [A, hbc, Ne.symm hb]
      · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp [A, hab, hac, Ne.symm h]
    rw [hz, center]
    exact div_pos (by exact_mod_cast Nat.factorial_pos n) (pow_pos hn0 n)

theorem bad_positive_distSq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hp : A.permanent < center n) : 0 < distSq A := by
  apply lt_of_not_ge
  intro hz
  have eqA : A = Matrix.of fun _ _ : Fin n => 1 / (n : ℝ) := by
    apply Matrix.ext
    intro i j
    have hle : (A i j - 1 / (n : ℝ)) ^ 2 ≤ 0 := by
      calc
        _ ≤ ∑ k, (A i k - 1 / (n : ℝ)) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ distSq A :=
          Finset.single_le_sum (f := fun k => ∑ l, (A k l - 1 / (n : ℝ)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
        _ ≤ _ := hz
    rw [Matrix.of_apply]
    exact eq_of_sub_eq_zero (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  rw [eqA, permanent_uniform] at hp
  exact lt_irrefl _ hp

theorem bad_strict {n : ℕ} (hn : 5 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hA : Good A) (hr : 0 ≤ r) (hd : distSq A ≤ r ^ 2) (hp : A.permanent < center n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      Good B ∧ distSq B < r ^ 2 ∧ B.permanent < center n := by
  let B (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    t * (A i j - 1 / (n : ℝ)) + 1 / (n : ℝ)
  have hB1 : B 1 = A := by
    apply Matrix.ext
    intro i j
    simp [B]
  have hcont : Continuous fun t => (B t).permanent := by
    simp only [Matrix.permanent, B, Matrix.of_apply]
    refine continuous_finsetSum _ fun σ _ => ?_
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_id.mul continuous_const).add continuous_const
  have hnear : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), (B t).permanent < center n := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply hcont.continuousAt.eventually_lt continuousAt_const
    simpa [hB1] using hp
  have hint : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, htB⟩ := (hint.and hnear).exists
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hconst : (∑ _j : Fin n, 1 / (n : ℝ)) = 1 := by simp [hn0.ne']
  refine ⟨B t, ⟨?_, ?_⟩, ?_, htB⟩
  · intro i
    simp only [B, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hA.1, hconst, sub_self, mul_zero, zero_add]
  · intro j
    simp only [B, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hA.2, hconst, sub_self, mul_zero, zero_add]
  · have heq : distSq (B t) = t ^ 2 * distSq A := by
      simp only [distSq, B, Matrix.of_apply, add_sub_cancel_right, mul_pow, Finset.mul_sum]
    have hrpos : 0 < r := lt_of_le_of_ne hr (by
      intro h
      rw [← h] at hd
      linarith [bad_positive_distSq hp])
    rw [heq]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (sq_nonneg t))
    apply mul_lt_of_lt_one_left (sq_pos_of_pos hrpos)
    simpa using (sq_lt_sq₀ ht.1.le zero_le_one).mpr ht.2

noncomputable def dcBall {n : ℕ} (t : ℝ) (Y : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 / (n : ℝ) + (2 * t / (1 + dcNorm Y)) * Y i j

theorem dc_dpos {n : ℕ} (Y : Fin n → Fin n → ℝ) : 0 < 1 + dcNorm Y := by
  unfold dcNorm
  positivity

theorem dc_row {n : ℕ} (hn : 5 ≤ n) (x : Fin n × Fin n → ℝ) (i : Fin n) :
    ∑ j, dcY (1 / (n : ℝ)) x i j = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [dcY, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun j k => x (k,j))]
  field_simp
  ring

theorem dc_col {n : ℕ} (hn : 5 ≤ n) (x : Fin n × Fin n → ℝ) (j : Fin n) :
    ∑ i, dcY (1 / (n : ℝ)) x i j = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [dcY, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem dc_good {n : ℕ} (hn : 5 ≤ n) (x : Fin n × Fin n → ℝ) (t : ℝ) :
    Good (dcBall t (dcY (1 / (n : ℝ)) x)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · intro i
    simp only [dcBall, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dc_row hn x]
    field_simp
    ring
  · intro j
    simp only [dcBall, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dc_col hn x]
    field_simp
    ring

theorem dc_bound {n : ℕ} (Y : Fin n → Fin n → ℝ) (t : ℝ) :
    distSq (dcBall t Y) ≤ t ^ 2 := by
  have hd := dc_dpos Y
  simp only [distSq, dcBall, Matrix.of_apply, add_sub_cancel_left, mul_pow, ← Finset.mul_sum]
  change (2 * t / (1 + dcNorm Y)) ^ 2 * dcNorm Y ≤ t ^ 2
  field_simp
  nlinarith [sq_nonneg (t * (dcNorm Y - 1))]

theorem dc_eval {n : ℕ} (t : ℚ) (x : Fin n × Fin n → ℝ) :
    MvPolynomial.aeval x (testPoly n t) =
      (∏ i, (1 - x i ^ 2)) * ((1 + dcNorm (dcY (1 / (n : ℝ)) x)) ^ n *
        ((dcBall (t : ℝ) (dcY (1 / (n : ℝ)) x)).permanent - center n)) := by
  let Y := dcY (1 / (n : ℝ)) x
  let d := 1 + dcNorm Y
  have hd : 0 < d := dc_dpos Y
  have he : (Matrix.of fun i j => d * (1 / (n : ℝ)) + 2 * (t : ℝ) * Y i j) =
      d • dcBall (t : ℝ) Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dcBall]
    change d * (1 / (n : ℝ)) + 2 * (t : ℝ) * Y i j =
      d * (1 / (n : ℝ) + (2 * (t : ℝ) / d) * Y i j)
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
  calc
    _ = (∏ i, (1 - x i ^ 2)) *
        ((Matrix.of fun i j => d * (1 / (n : ℝ)) + 2 * (t : ℝ) * Y i j).permanent -
          d ^ n * center n) := by
      simp only [testPoly, Matrix.permanent, Matrix.of_apply, d, Y, dcY, dcNorm, center,
        map_sum, map_prod, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_div₀, map_natCast]
      rfl
    _ = _ := by
      rw [he, Matrix.permanent_smul, Fintype.card_fin, ← mul_sub]

theorem test_boundary {n : ℕ} {t : ℚ} {x : Fin n × Fin n → ℝ}
    (_hx : ∀ i, |x i| ≤ 1) (hb : ∃ i, |x i| = 1) :
    MvPolynomial.aeval x (testPoly n t) = 0 := by
  rw [dc_eval]
  apply mul_eq_zero_of_left
  obtain ⟨i, hi⟩ := hb
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [← sq_abs, hi, one_pow, sub_self]

theorem test_sound {n : ℕ} {t : ℚ} {x : Fin n × Fin n → ℝ}
    (hn : 5 ≤ n) (_ht : 0 < t) (hx : ∀ i, |x i| ≤ 1)
    (hp : MvPolynomial.aeval x (testPoly n t) < 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Good A ∧ distSq A ≤ (t : ℝ)^2 ∧ A.permanent < center n := by
  let Y := dcY (1 / (n : ℝ)) x
  refine ⟨dcBall t Y, dc_good hn x _, dc_bound Y _, ?_⟩
  by_contra! h
  rw [dc_eval] at hp
  refine hp.not_ge (mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (mul_nonneg
    (pow_nonneg (dc_dpos Y).le _) (sub_nonneg.mpr h)))
  exact sub_nonneg.mpr (by simpa using sq_le_sq' (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2)

theorem dc_inverse {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hn : 5 ≤ n) (ht : 0 < t) (hA : Good A) (ha : distSq A < t ^ 2) :
    ∃ x : Fin n × Fin n → ℝ, (∀ i, |x i| < 1) ∧ dcBall t (dcY (1 / (n : ℝ)) x) = A := by
  let z := t + Real.sqrt (t ^ 2 - distSq A)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htz : t < z := lt_add_of_pos_right t (Real.sqrt_pos.2 (sub_pos.mpr ha))
  have hz := ht.trans htz
  have hzEq : 2 * t * z = z ^ 2 + distSq A := by
    unfold z
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr ha.le)]
  let x : Fin n × Fin n → ℝ := fun ij => (A ij.1 ij.2 - 1 / (n : ℝ)) / z
  refine ⟨x, ?_, ?_⟩
  · rintro ⟨i,j⟩
    have hi : (A i j - 1 / (n : ℝ)) ^ 2 ≤ distSq A := by
      apply le_trans (b := ∑ k, (A i k - 1 / (n : ℝ)) ^ 2)
      · exact Finset.single_le_sum (f := fun k => (A i k - 1 / (n : ℝ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      · exact Finset.single_le_sum (f := fun l => ∑ k, (A l k - 1 / (n : ℝ)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hil := abs_lt_of_sq_lt_sq (hi.trans_lt ha) ht.le
    simp only [x, abs_div, abs_of_pos hz, div_lt_iff₀ hz, one_mul]
    exact hil.trans htz
  · have hr (i : Fin n) : ∑ j, x (i,j) = 0 := by
      simp only [x, ← Finset.sum_div, Finset.sum_sub_distrib, hA.1, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn0.ne', sub_self, zero_div]
    have hc (j : Fin n) : ∑ i, x (i,j) = 0 := by
      simp only [x, ← Finset.sum_div, Finset.sum_sub_distrib, hA.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn0.ne', sub_self, zero_div]
    have hY (i j : Fin n) : dcY (1 / (n : ℝ)) x i j = x (i,j) := by
      simp only [dcY, hr, hc, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
    have hs : dcNorm (dcY (1 / (n : ℝ)) x) = distSq A / z ^ 2 := by
      simp only [dcNorm, hY, x, div_pow, ← Finset.sum_div, distSq]
    have hscale : 2 * t / (1 + dcNorm (dcY (1 / (n : ℝ)) x)) = z := by
      rw [div_eq_iff (dc_dpos _).ne', hs]
      field_simp
      linarith
    ext i j
    simp only [dcBall, Matrix.of_apply, hscale, hY, x, mul_div_cancel₀ _ hz.ne']
    ring

theorem test_complete {n : ℕ} {t : ℚ} (hn : 5 ≤ n) (ht : 0 < t)
    (h : ∃ A : Matrix (Fin n) (Fin n) ℝ, Good A ∧ distSq A < (t : ℝ)^2 ∧
      A.permanent < center n) :
    ∃ x : Fin n × Fin n → ℝ, (∀ i, |x i| ≤ 1) ∧ MvPolynomial.aeval x (testPoly n t) < 0 := by
  obtain ⟨A, hA, ha, hp⟩ := h
  obtain ⟨x, hx, he⟩ := dc_inverse hn (by exact_mod_cast ht) hA ha
  refine ⟨x, fun i => (hx i).le, ?_⟩
  rw [dc_eval, he]
  refine mul_neg_of_pos_of_neg (Finset.prod_pos fun i _ => ?_) (mul_neg_of_pos_of_neg
    (pow_pos (dc_dpos _) _) (sub_neg.mpr hp))
  exact sub_pos.mpr (by simpa using sq_lt_sq' (abs_lt.mp (hx i)).1 (abs_lt.mp (hx i)).2)

section Elimination
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem basisBox_mem (P : MvPolynomial σ ℚ) (a : σ →₀ ℕ) :
    a ∈ basisBox P ↔ (∑ i : σ, a i) ≤ cutoff P := by
  rw [basisBox, mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  rw [mem_Iic, Finsupp.le_def]
  intro i
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

theorem rowPoly_small (P : MvPolynomial σ ℚ) (a : ↥(basisBox P)) :
    (rowPoly P a.val).totalDegree ≤ cutoff P := by
  have hm (b : σ →₀ ℕ) : (monomial b (1 : ℚ)).totalDegree ≤ ∑ i, b i := by
    rw [totalDegree_monomial b one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  unfold rowPoly
  split
  next he =>
    have h : ∀ i, a.val i ≤ orderD P := by
      intro i
      by_contra! hc
      have : i ∈ highVars P a.val := mem_filter.mpr ⟨mem_univ _, hc.le⟩
      simp [he] at this
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ((hm _).trans ?_) _)
    simpa only [sum_const, card_univ, smul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => h i)
  next =>
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro i hi
    have hle : Finsupp.single i (orderD P) ≤ a.val :=
      Finsupp.single_le_iff.mpr (mem_filter.mp hi).2
    have hadd : (∑ j, (a.val - Finsupp.single i (orderD P)) j) + orderD P =
        ∑ j, a.val j := by
      have h := congrArg (fun b : σ →₀ ℕ => ∑ j, b j) (tsub_add_cancel_of_le hle)
      simpa only [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply,
        sum_ite_eq, mem_univ, if_true] using h
    have hd : (pderiv i P).totalDegree ≤ orderD P :=
      Nat.le_succ_of_le (le_sup (f := fun j => (pderiv j P).totalDegree) (mem_univ i))
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hm _) hd).trans
      (hadd.le.trans ((basisBox_mem P _).mp a.property)))


noncomputable def powerVec (x : σ → ℝ) (a : σ →₀ ℕ) : ℝ :=
  aeval x (monomial a (1 : ℚ))

theorem rowPoly_vec (P : MvPolynomial σ ℚ) (a : ↥(basisBox P)) (x : σ → ℝ) :
    (∑ b : ↥(basisBox P), ((coeff b.val (rowPoly P a.val) : ℚ) : ℝ) * powerVec x b.val) =
    aeval x (rowPoly P a.val) := by
  let Q := rowPoly P a.val
  have hs : Q.support ⊆ basisBox P := by
    intro b hb
    apply (basisBox_mem P _).mpr
    have h := le_totalDegree hb
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans (rowPoly_small P a)
  let f := fun b => ((coeff b Q : ℚ) : ℝ) * powerVec x b
  have ht := sum_subtype (F := inferInstanceAs (Fintype ↥(basisBox P))) (basisBox P) (p := fun b => b ∈ basisBox P) (fun b => Iff.rfl) f
  change (∑ b : ↥(basisBox P), f b.val) = aeval x Q
  rw [← ht, ← sum_subset hs (f := f) (by
    intro b _ hb
    simp [f, notMem_support_iff.mp hb])]
  conv => rhs; rw [Q.as_sum, map_sum]
  apply sum_congr rfl
  intro b _
  simp [f, powerVec, aeval_monomial]


noncomputable def specAt (k z : ℝ) : Polynomial (Polynomial ℚ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) z) k

theorem specAt_pencil (P : MvPolynomial σ ℚ) (k z : ℝ) (a b : ↥(basisBox P)) :
    ((specAt k z).mapMatrix (pencil P)) a b =
      (if a = b then 1 else 0) +
      (if highVars P a.val = ∅ then z else k) * ((coeff b.val (rowPoly P a.val) : ℚ) : ℝ) := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pencil, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply, map_add, map_mul, dial, apply_ite, map_one]
  simp [specAt, Polynomial.eval₂RingHom]

theorem eliminant_ne (P : MvPolynomial σ ℚ) : eliminant P ≠ 0 := by
  have h : (specAt 0 0).mapMatrix (pencil P) = 1 := by
    ext a b
    simp [specAt_pencil, Matrix.one_apply]
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro he
  have hc := (specAt 0 0).map_det (pencil P)
  rw [he, map_zero, h, Matrix.det_one] at hc
  exact zero_ne_one hc

theorem rowPoly_zero (P : MvPolynomial σ ℚ) (a : σ →₀ ℕ) (x : σ → ℝ) (k z : ℝ)
    (hx : ∀ i, (x i) ^ orderD P = -k * aeval x (pderiv i P))
    (hz : z * aeval x P = -1) :
    powerVec x a + (if highVars P a = ∅ then z else k) * aeval x (rowPoly P a) = 0 := by
  by_cases he : highVars P a = ∅
  · rw [if_pos he, rowPoly, if_pos he, map_mul, mul_left_comm, hz]
    simp [powerVec]
  rw [if_neg he, rowPoly, if_neg he, map_mul, aeval_C, map_sum, mul_left_comm, mul_sum]
  have hv (i : σ) (hi : i ∈ highVars P a) :
      k * aeval x (monomial (a - Finsupp.single i (orderD P)) (1 : ℚ) * pderiv i P) =
        -powerVec x a := by
    have hle : Finsupp.single i (orderD P) ≤ a :=
      Finsupp.single_le_iff.mpr (mem_filter.mp hi).2
    have ha : monomial a (1 : ℚ) =
        monomial (a - Finsupp.single i (orderD P)) (1 : ℚ) * X i ^ orderD P := by
      rw [← monomial_add_single, tsub_add_cancel_of_le hle]
    rw [powerVec, ha, map_mul, map_mul, map_pow, aeval_X, hx]
    ring
  rw [sum_congr rfl hv, sum_const, nsmul_eq_mul]
  have hn : ((highVars P a).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  simp only [map_inv₀, map_natCast]
  field_simp
  ring


theorem specAt_zero (P : MvPolynomial σ ℚ) (x : σ → ℝ) (k z : ℝ)
    (hx : ∀ i, (x i) ^ orderD P = -k * aeval x (pderiv i P))
    (hz : z * aeval x P = -1) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) z) k (pencil P).det = 0 := by
  change specAt k z (pencil P).det = 0
  rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun b => powerVec x b.val, ?_, ?_⟩
  · intro h
    have h0 : (0 : σ →₀ ℕ) ∈ basisBox P := (basisBox_mem _ _).mpr (by simp)
    have hc := congrFun h ⟨0, h0⟩
    simp [powerVec] at hc
  · funext a
    simp only [Matrix.mulVec, dotProduct, specAt_pencil, add_mul, sum_add_distrib,
      ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
    simp_rw [mul_assoc]
    have hh := rowPoly_zero P a.val x k z hx hz
    by_cases he : highVars P a.val = ∅ <;>
      simpa only [he, if_true, if_false, ← mul_sum, rowPoly_vec] using hh

end Elimination

section Perturbation
open MvPolynomial Filter Topology

theorem critical_continuous {σ : Type} (P : MvPolynomial σ ℚ) :
    Continuous (fun x : σ → ℝ => aeval x P) := by
  simpa only [aeval_def, eval_map] using
    (MvPolynomial.map (algebraMap ℚ ℝ) P).continuous_eval

theorem critical_coordinate_deriv {σ : Type} [DecidableEq σ] (P : MvPolynomial σ ℚ)
    (y : σ → ℝ) (i : σ) (t : ℝ) :
    HasDerivAt (fun z : ℝ => aeval (Function.update y i z) P)
      (aeval (Function.update y i t) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [aeval_C, pderiv_C, map_zero]
      exact hasDerivAt_const _ _
  | add p q hp hq =>
      simp only [map_add]
      exact hp.fun_add hq
  | mul_X p j hp =>
      have hj : HasDerivAt (fun z : ℝ => aeval (Function.update y i z) (X j : MvPolynomial σ ℚ))
          (aeval (Function.update y i t) (pderiv i (X j : MvPolynomial σ ℚ))) t := by
        by_cases he : j = i
        · subst j
          simp only [aeval_X, Function.update_self, pderiv_X_self, map_one]
          exact hasDerivAt_id' _
        · simp only [aeval_X, Function.update_of_ne he, pderiv_X_of_ne he, map_zero]
          exact hasDerivAt_const _ _
      simp only [map_mul, pderiv_mul, map_add]
      exact hp.fun_mul hj

theorem critical_penalty_deriv {σ : Type} [Fintype σ] [DecidableEq σ] (D : ℕ)
    (y : σ → ℝ) (i : σ) :
    HasDerivAt (fun z : ℝ => ∑ j : σ, (Function.update y i z j) ^ (D + 1) / ((D + 1 : ℕ) : ℝ))
      ((y i)^D) (y i) := by
  have hd (j : σ) : HasDerivAt
      (fun z : ℝ => (Function.update y i z j) ^ (D + 1) / ((D + 1 : ℕ) : ℝ))
      (if j = i then (y i)^D else 0) (y i) := by
    by_cases he : j = i
    · subst j
      simp only [Function.update_self, if_true]
      refine (((hasDerivAt_id' (y i)).fun_pow (D + 1)).div_const _).congr_deriv ?_
      rw [mul_one, Nat.add_sub_cancel, mul_div_cancel_left₀ _ (by positivity)]
    · simp only [Function.update_of_ne he, if_neg he]
      exact hasDerivAt_const _ _
  simpa using (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j))

theorem critical_coordinate_min {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℚ) (D : ℕ) (k : ℝ) (y : σ → ℝ) (i : σ)
    (hy : ∀ j, |y j| ≤ 1) (hi : |y i| < 1)
    (hmin : ∀ z : σ → ℝ, (∀ j, |z j| ≤ 1) →
      k * aeval y P + (∑ j : σ, (y j)^(D + 1) / ((D + 1 : ℕ) : ℝ)) ≤
      k * aeval z P + (∑ j : σ, (z j)^(D + 1) / ((D + 1 : ℕ) : ℝ))) :
    (y i)^D = -k * aeval y (pderiv i P) := by
  let F := fun t : ℝ => k * aeval (Function.update y i t) P +
      ∑ j : σ, (Function.update y i t j)^(D + 1) / ((D + 1 : ℕ) : ℝ)
  have hl : IsMinOn F (Set.Icc (-1) 1) (y i) := by
    apply isMinOn_iff.mpr
    intro t ht
    dsimp only [F]
    rw [Function.update_eq_self]
    apply hmin
    intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      exact abs_le.mpr ht
    · rw [Function.update_of_ne he]
      exact hy j
  have hd : HasDerivAt F (k * aeval y (pderiv i P) + (y i)^D) (y i) := by
    have hp := critical_coordinate_deriv P y i (y i)
    rw [Function.update_eq_self] at hp
    exact (hp.const_mul k).fun_add (critical_penalty_deriv D y i)
  have hlt := abs_lt.mp hi
  have hz := (hl.isLocalMin (Icc_mem_nhds hlt.1 hlt.2)).hasDerivAt_eq_zero hd
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right hz

theorem critical_cube_compact {σ : Type} :
    IsCompact {y : σ → ℝ | ∀ i, |y i| ≤ 1} := by
  have heq : {y : σ → ℝ | ∀ i, |y i| ≤ 1} =
      Set.univ.pi (fun _ : σ => Set.Icc (-1 : ℝ) 1) := by
    ext y
    simp [abs_le, Pi.le_def, forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem critical_seq {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℚ) (D : ℕ) (m : ℝ) (hneg : m < 0)
    (hmin : ∀ y : σ → ℝ, (∀ i, |y i| ≤ 1) → m ≤ aeval y P)
    (hatt : ∃ y : σ → ℝ, (∀ i, |y i| ≤ 1) ∧ aeval y P = m)
    (hbound : ∀ y : σ → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) → 0 ≤ aeval y P) :
    ∃ x : ℕ → σ → ℝ, Tendsto (fun k => aeval (x k) P) atTop (𝓝 m) ∧
      ∀ᶠ k in atTop, ∀ i, (x k i)^D = -(k : ℝ) * aeval (x k) (pderiv i P) := by
  obtain ⟨a, ha, hma⟩ := hatt
  let S := {y : σ → ℝ | ∀ i, |y i| ≤ 1}
  have hS : IsCompact S := critical_cube_compact
  have hne : S.Nonempty := ⟨a, ha⟩
  let Q := fun y : σ → ℝ => ∑ j : σ, (y j)^(D + 1) / ((D + 1 : ℕ) : ℝ)
  have hQ : Continuous Q := by
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).pow _).div_const _
  obtain ⟨b, _, hb⟩ := hS.exists_isMinOn hne hQ.continuousOn
  let F := fun (k : ℕ) (y : σ → ℝ) => (k : ℝ) * aeval y P + Q y
  have hf (k : ℕ) : ∃ y ∈ S, IsMinOn (F k) S y :=
    hS.exists_isMinOn hne ((continuous_const.mul (critical_continuous P)).add hQ).continuousOn
  choose x hx hfx using hf
  have hlim : Tendsto (fun k => aeval (x k) P) atTop (𝓝 m) := by
    have hu : Tendsto (fun k : ℕ => m + (Q a - Q b) / (k : ℝ)) atTop (𝓝 m) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := m)).add
        (tendsto_const_div_atTop_nhds_zero_nat (Q a - Q b))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun k => hmin (x k) (hx k)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hka := isMinOn_iff.mp (hfx k) a ha
    dsimp only [F] at hka
    rw [hma] at hka
    have hkb := isMinOn_iff.mp hb (x k) (hx k)
    rw [← sub_le_iff_le_add', le_div_iff₀ hk']
    linarith only [hka, hkb]
  refine ⟨x, hlim, ?_⟩
  filter_upwards [hlim.eventually_lt tendsto_const_nhds hneg] with k hk
  intro i
  have hi : |x k i| < 1 := lt_of_le_of_ne (hx k i)
    (fun he => hk.not_ge (hbound (x k) (hx k) ⟨i, he⟩))
  exact critical_coordinate_min P D (k : ℝ) (x k) i (hx k) hi (isMinOn_iff.mp (hfx k))

end Perturbation

section Leading
open Filter Topology

theorem leading_limit (Q : Polynomial (Polynomial ℚ)) (z : ℕ → ℝ) (b : ℝ)
    (hz : Tendsto z atTop (𝓝 b))
    (he : ∀ᶠ k in atTop,
      Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) (z k)) (k : ℝ) Q = 0) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) b Q.leadingCoeff = 0 := by
  let f := fun (i k : ℕ) =>
    Polynomial.eval₂ (algebraMap ℚ ℝ) (z k) (Q.coeff i) * (k : ℝ)⁻¹ ^ (Q.natDegree - i)
  let L := fun i : ℕ =>
    Polynomial.eval₂ (algebraMap ℚ ℝ) b (Q.coeff i) * (0 : ℝ) ^ (Q.natDegree - i)
  have hf (i : ℕ) : Tendsto (f i) atTop (𝓝 (L i)) := by
    have hc := ((Q.coeff i).continuous_eval₂ (algebraMap ℚ ℝ)).continuousAt.tendsto.comp hz
    exact hc.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (Q.natDegree - i))
  have hlo : ∑ i ∈ Finset.range Q.natDegree, L i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hdi := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    dsimp only [L]
    rw [zero_pow hdi.ne', mul_zero]
  have hl : ∑ i ∈ Finset.range (Q.natDegree + 1), L i =
      Polynomial.eval₂ (algebraMap ℚ ℝ) b Q.leadingCoeff := by
    rw [Finset.sum_range_succ, hlo, zero_add]
    dsimp only [L]
    rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
  have hlim := tendsto_finsetSum (Finset.range (Q.natDegree + 1)) (fun i _ => hf i)
  rw [hl] at hlim
  apply tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℕ), he] with k hk hek
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc
    ∑ i ∈ Finset.range (Q.natDegree + 1), f i k =
        Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) (z k)) (k : ℝ) Q *
          ((k : ℝ) ^ Q.natDegree)⁻¹ := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hdi : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [f]
      rw [inv_pow, pow_sub₀ _ hk' hdi, mul_inv_rev, inv_inv, mul_assoc]
      rfl
    _ = 0 := by rw [hek, zero_mul]

theorem rootCap_pos (H : Polynomial ℚ) : 0 < rootCap H := Nat.succ_pos _

theorem rootCap_ge_cauchyBound (H : Polynomial ℚ) :
    ((H.map (algebraMap ℚ ℝ)).cauchyBound : ℝ) ≤ (rootCap H : ℝ) := by
  let V := (∑ i ∈ Finset.range H.natDegree, |H.coeff i|) / |H.leadingCoeff| + 1
  have hv : (V : ℝ) ≤ (rootCap H : ℝ) := by
    have h := Rat.cast_mono (K := ℝ) (Nat.le_ceil V)
    rw [Rat.cast_natCast] at h
    unfold rootCap
    rw [Nat.cast_add, Nat.cast_one]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ hv
  let G := H.map (algebraMap ℚ ℝ)
  have hs : (Finset.range G.natDegree).sup (fun i => ‖G.coeff i‖₊) ≤
      ∑ i ∈ Finset.range G.natDegree, ‖G.coeff i‖₊ := by
    refine Finset.sup_le fun i hi => Finset.single_le_sum (f := fun j => ‖G.coeff j‖₊) ?_ hi
    exact fun j _ => bot_le
  have hsr := NNReal.coe_le_coe.mpr hs
  have inj := (algebraMap ℚ ℝ).injective
  dsimp only [G] at hsr
  rw [NNReal.coe_sum, Polynomial.natDegree_map_eq_of_injective inj] at hsr
  simp only [coe_nnnorm, Polynomial.coeff_map, eq_ratCast, Real.norm_eq_abs] at hsr
  dsimp only [V]
  rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
    Polynomial.natDegree_map_eq_of_injective inj, Polynomial.leadingCoeff_map_of_injective inj,
    coe_nnnorm, eq_ratCast, Real.norm_eq_abs, Rat.cast_add, Rat.cast_div, Rat.cast_sum,
    Rat.cast_abs, Rat.cast_one]
  simp only [Rat.cast_abs, Polynomial.coeff_map, eq_ratCast]
  exact add_le_add_left (div_le_div_of_nonneg_right hsr (abs_nonneg _)) _

theorem rootCap_gap (H : Polynomial ℚ) (hH : H ≠ 0) (m : ℝ) (hm : m < 0)
    (hz : Polynomial.eval₂ (algebraMap ℚ ℝ) (-(1/m)) H = 0) :
    m < -(1 / (rootCap H : ℝ)) := by
  have hr : (H.map (algebraMap ℚ ℝ)).IsRoot (-(1 / m)) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hz
  have hb := NNReal.coe_lt_coe.mpr (hr.norm_lt_cauchyBound (Polynomial.map_ne_zero hH))
  rw [coe_nnnorm, Real.norm_eq_abs] at hb
  have hc : (0 : ℝ) < rootCap H := by exact_mod_cast rootCap_pos H
  apply lt_neg.mpr
  apply (one_div_lt (neg_pos.mpr hm) hc).mp
  rw [div_neg]
  exact (le_abs_self _).trans_lt (hb.trans_le (rootCap_ge_cauchyBound H))

end Leading

section Grid
variable {σ : Type}

theorem mass_pos (P : MvPolynomial σ ℚ) : 0 < mass P := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem eval_le_mass (P : MvPolynomial σ ℚ) (x : σ → ℚ) (hx : ∀ i, |x i| ≤ 1) :
    MvPolynomial.eval x P ≤ mass P := by
  rw [MvPolynomial.eval_eq, mass]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  refine Finset.sum_le_sum fun d _ => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hx i)

theorem grid_bounded (N : ℕ) (i : Fin (N + 1)) : |(gridValue N i : ℝ)| ≤ 1 := by
  by_cases hn : N = 0
  · subst N
    simp [gridValue]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hi : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [gridValue]
  push_cast
  rw [abs_le]
  constructor
  · linarith [show 0 ≤ 2 * (i.val : ℝ) / N by positivity]
  · have hle : 2 * (i.val : ℝ) / N ≤ 2 := (div_le_iff₀ hN).mpr (by linarith)
    linarith

theorem grid_close (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ i : Fin (N + 1), |(gridValue N i : ℝ) - x| ≤ 2 / N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnx := abs_le.mp hx
  let y : ℝ := (x + 1) * N / 2
  have hy : 0 ≤ y := by
    have : 0 ≤ x + 1 := by linarith [hnx.1]
    exact div_nonneg (mul_nonneg this hNR.le) (by norm_num)
  have hyN : y ≤ N := by
    dsimp [y]
    nlinarith [hnx.2]
  refine ⟨⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hyN)⟩, ?_⟩
  rw [gridValue]
  push_cast
  have hy1 : (⌊y⌋₊ : ℝ) ≤ (x + 1) * N / 2 := Nat.floor_le hy
  have hy2 : (x + 1) * N / 2 < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [abs_le]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

theorem grid_abs_prod_le (x : σ → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (d : σ →₀ ℕ) (s : Finset σ) : |∏ i ∈ s, x i ^ d i| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hx i)

theorem grid_monomial_lip (x y : σ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (ε : ℝ) (hxy : ∀ i, |x i - y i| ≤ ε) (d : σ →₀ ℕ) (s : Finset σ) :
    |(∏ i ∈ s, x i ^ d i) - ∏ i ∈ s, y i ^ d i| ≤ ε * ↑(∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Nat.cast_add, mul_add]
    have hp : |x i ^ d i - y i ^ d i| ≤ ε * (d i : ℝ) := by
      apply (abs_pow_sub_pow_le (x i) (y i) (d i)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (hxy i) (Nat.cast_nonneg _))
      apply mul_le_of_le_one_right (by positivity)
      exact pow_le_one₀ ((abs_nonneg _).trans (le_max_left _ _)) (max_le (hx i) (hy i))
    have hpy : |y i ^ d i| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hy i)
    have hsplit (a b c e : ℝ) : a * b - c * e = (a - c) * b + c * (b - e) := by ring
    rw [hsplit]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) (grid_abs_prod_le x hx d s)).trans hp)
      ((mul_le_of_le_one_left (abs_nonneg _) hpy).trans ih)

theorem grid_lipschitz (P : MvPolynomial σ ℚ) (x y : σ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hxy : ∀ i, |x i - y i| ≤ ε) :
    |MvPolynomial.aeval x P - MvPolynomial.aeval y P| ≤
      (mass P : ℝ) * (ε * (P.totalDegree : ℝ)) := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have hmass : (∑ d ∈ P.support, |(algebraMap ℚ ℝ) (MvPolynomial.coeff d P)|) ≤
      (mass P : ℝ) := by
    rw [mass, Rat.cast_add, Rat.cast_sum, Rat.cast_one]
    simp only [Rat.cast_abs]
    exact le_add_of_nonneg_left zero_le_one
  apply le_trans _ (mul_le_mul_of_nonneg_right hmass (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (grid_monomial_lip x y hx hy ε hxy d d.support).trans
  apply mul_le_mul_of_nonneg_left _ hε
  exact Nat.cast_le.mpr (MvPolynomial.le_totalDegree hd)

theorem grid_eval_cast (P : MvPolynomial σ ℚ) (x : σ → ℚ) :
    (MvPolynomial.eval x P : ℝ) = MvPolynomial.aeval (fun i => (x i : ℝ)) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  push_cast
  rfl

theorem grid_error (P : MvPolynomial σ ℚ) (B : ℕ) (hB : 0 < B) :
    (mass P : ℝ) * (2 / (gridSize P B : ℝ) * (P.totalDegree : ℝ)) ≤
      1 / (2 * (B : ℝ)) := by
  have hN : (0 : ℝ) < gridSize P B := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hbound : 4 * (B : ℝ) * (P.totalDegree : ℝ) * (mass P : ℝ) ≤ gridSize P B := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (4 * (B : ℚ) * (P.totalDegree : ℚ) * mass P))
    push_cast at h
    rw [gridSize, Nat.cast_add, Nat.cast_one]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  field_simp
  linarith

theorem grid_approx (P : MvPolynomial σ ℚ) (B : ℕ) (hB : 0 < B)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hp : MvPolynomial.aeval x P < -(1 / (B : ℝ))) :
    ∃ u : σ → Fin (gridSize P B + 1),
      MvPolynomial.eval (fun i => gridValue (gridSize P B) (u i)) P < -(1 / (2 * (B : ℚ))) := by
  have hN : 0 < gridSize P B := Nat.succ_pos _
  choose u hu using fun i => grid_close (gridSize P B) hN (x i) (hx i)
  refine ⟨u, ?_⟩
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [grid_eval_cast]
  push_cast
  have he := (grid_lipschitz P _ x (fun i => grid_bounded _ (u i)) hx _
    (by positivity) hu).trans (grid_error P B hB)
  have hdouble : 1 / (B : ℝ) = 2 * (1 / (2 * (B : ℝ))) := by
    have h : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    field_simp
  rw [hdouble] at hp
  linarith [(abs_le.mp he).2]

end Grid

section Moments
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem gridMoment_eq (N : ℕ) (Q : MvPolynomial σ ℚ) :
    gridMoment N Q = ∑ u : σ → Fin (N + 1),
      MvPolynomial.eval (fun i => gridValue N (u i)) Q := by
  simp only [gridMoment, MvPolynomial.eval_eq]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_sum (fun i : σ => fun j : Fin (N + 1) => gridValue N j ^ d i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

theorem moment_eval (N : ℕ) (P : MvPolynomial σ ℚ) (k : ℕ) :
    gridMoment N ((MvPolynomial.C (mass P) - P) ^ k) =
    ∑ u : σ → Fin (N + 1),
      (mass P - MvPolynomial.eval (fun i => gridValue N (u i)) P) ^ k := by
  simp only [gridMoment_eq, map_pow, map_sub, MvPolynomial.eval_C]

theorem moment_bounded {σ : Type} (N : ℕ) (P : MvPolynomial σ ℚ) (u : σ → Fin (N + 1)) :
    0 ≤ mass P - MvPolynomial.eval (fun i => gridValue N (u i)) P := by
  refine sub_nonneg.mpr (eval_le_mass P _ fun i => ?_)
  exact_mod_cast grid_bounded N (u i)

theorem detects_sound (P : MvPolynomial σ ℚ) (B : ℕ) (h : detects P B) :
    ∃ x : σ → ℝ, (∀ i, |x i| ≤ 1) ∧ MvPolynomial.aeval x P < 0 := by
  let N := gridSize P B
  let k := momentPower P B
  by_contra! hn
  rw [detects, moment_eval] at h
  apply h.not_ge
  calc
    _ ≤ ∑ _u : σ → Fin (N + 1), mass P ^ k := by
      refine Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (moment_bounded N P u) ?_ k
      apply sub_le_self
      apply (Rat.cast_nonneg (K := ℝ)).mp
      rw [grid_eval_cast]
      exact hn _ (fun i => grid_bounded N (u i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, N, k]

theorem moment_bernoulli {c b l v : ℚ} {k : ℕ} (hc : 0 < c) (hb : 0 < b)
    (hk : 2 * b * c * l ≤ k) (hv : v < -(1 / (2 * b))) :
    l * c ^ k < (c - v) ^ k := by
  have hp : 0 < 2 * b * c := by positivity
  have hkl : l ≤ (k : ℚ) * (1 / (2 * b * c)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hp, mul_comm]
    exact hk
  have ha : 0 < 1 / (2 * b * c) := by positivity
  calc
    l * c ^ k < (1 + (k : ℚ) * (1 / (2 * b * c))) * c ^ k :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hc k)
    _ ≤ (1 + 1 / (2 * b * c)) ^ k * c ^ k :=
      mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) _) (pow_nonneg hc.le k)
    _ ≤ (c - v) ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [add_mul, one_mul, ← div_div, div_mul_cancel₀ _ hc.ne']
      linarith

theorem moment_dominates (P : MvPolynomial σ ℚ) (B : ℕ) (hB : 0 < B)
    (N k : ℕ) (u : σ → Fin (N + 1))
    (hu : MvPolynomial.eval (fun i => gridValue N (u i)) P < -(1 / (2 * (B : ℚ))))
    (hk : 2 * (B : ℚ) * mass P * ((N : ℚ) + 1) ^ Fintype.card σ ≤ (k : ℚ)) :
    ((N : ℚ) + 1) ^ Fintype.card σ * mass P ^ k <
      gridMoment N ((MvPolynomial.C (mass P) - P) ^ k) := by
  rw [moment_eval]
  have hh := moment_bernoulli (mass_pos P) (Nat.cast_pos.mpr hB) hk hu
  refine hh.trans_le ?_
  exact Finset.single_le_sum (f := fun w : σ → Fin (N + 1) =>
      (mass P - MvPolynomial.eval (fun i => gridValue N (w i)) P) ^ k)
    (fun w _ => pow_nonneg (moment_bounded N P w) k) (Finset.mem_univ u)

theorem detects_complete (P : MvPolynomial σ ℚ) (B : ℕ) (hB : 0 < B) (x : σ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hp : MvPolynomial.aeval x P < -(1 / (B : ℝ))) : detects P B := by
  obtain ⟨u, hu⟩ := grid_approx P B hB x hx hp
  have hk : 2 * (B : ℚ) * mass P * ((gridSize P B : ℚ) + 1) ^ Fintype.card σ ≤
      (momentPower P B : ℚ) := by
    rw [momentPower, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  exact moment_dominates P B hB (gridSize P B) (momentPower P B) u hu hk

end Moments

theorem stepSum_succ (U : ℚ) (flag : ℚ → Bool) (k : ℕ) :
    stepSum U flag (k + 1) =
      if flag (stepSum U flag k + U / 2 ^ (k + 1)) = true then stepSum U flag k
      else stepSum U flag k + U / 2 ^ (k + 1) := by
  rfl

theorem stepSum_mono (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (k : ℕ) :
    stepSum U flag k ≤ stepSum U flag (k + 1) := by
  rw [stepSum_succ]
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (by positivity)

theorem stepSum_nonneg (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (k : ℕ) :
    0 ≤ stepSum U flag k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (stepSum_mono U flag hU k)

theorem expansion_bracket (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (r : ℝ)
    (hr : 0 ≤ r) (hb : r ≤ (U : ℝ))
    (hf : ∀ t : ℚ, 0 < t → (flag t = true ↔ r < (t : ℝ))) (k : ℕ) :
    (stepSum U flag k : ℝ) ≤ r ∧ r ≤ (stepSum U flag k : ℝ) + (U : ℝ) / 2 ^ k := by
  induction k with
  | zero => simpa [stepSum] using And.intro hr hb
  | succ k ih =>
    have hmid : 0 < stepSum U flag k + U / 2 ^ (k + 1) :=
      add_pos_of_nonneg_of_pos (stepSum_nonneg U flag hU k) (by positivity)
    have htest := hf _ hmid
    push_cast at htest
    rw [stepSum_succ]
    split
    · rename_i h
      exact ⟨ih.1, (htest.mp h).le⟩
    · rename_i h
      push_cast
      refine ⟨le_of_not_gt (fun hh => h (htest.mpr hh)), ?_⟩
      have hdouble : (U : ℝ) / 2 ^ k = 2 * ((U : ℝ) / 2 ^ (k + 1)) := by
        rw [pow_succ]
        field_simp
      linarith [ih.2]

theorem expansion_estimate (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (r : ℝ)
    (hr : 0 ≤ r) (hb : r ≤ (U : ℝ))
    (hf : ∀ t : ℚ, 0 < t → (flag t = true ↔ r < (t : ℝ))) (k : ℕ) :
    |r - (stepSum U flag k : ℝ)| ≤ (U : ℝ) / 2 ^ k := by
  obtain ⟨hl, hu⟩ := expansion_bracket U flag hU r hr hb hf k
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem stepSum_le (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (k : ℕ) :
    stepSum U flag k ≤ U := by
  have h : stepSum U flag k + U / 2 ^ k ≤ U := by
    induction k with
    | zero => simp [stepSum]
    | succ k ih =>
      have hdouble : U / 2 ^ k = 2 * (U / 2 ^ (k + 1)) := by
        rw [pow_succ]
        field_simp
      have hpos : 0 < U / 2 ^ (k + 1) := by positivity
      rw [stepSum_succ]
      split <;> linarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

theorem expansion_sum (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (r : ℝ)
    (hr : 0 ≤ r) (hb : r ≤ (U : ℝ))
    (hf : ∀ t : ℚ, 0 < t → (flag t = true ↔ r < (t : ℝ))) :
    HasSum (fun k : ℕ => ((stepSum U flag (k + 1) - stepSum U flag k : ℚ) : ℝ)) r := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun k => Rat.cast_nonneg.mpr (sub_nonneg.mpr (stepSum_mono U flag hU k))) r).mpr
  have hzero : stepSum U flag 0 = 0 := rfl
  simp only [← Rat.cast_sum, Finset.sum_range_sub (stepSum U flag), hzero, sub_zero]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).const_div_atTop
    (U : ℝ)
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hlim
  rw [Real.dist_eq, abs_sub_comm]
  exact expansion_estimate U flag hU r hr hb hf k

theorem expansion_eq (U : ℚ) (flag : ℚ → Bool) (hU : 0 < U) (r : ℝ)
    (hr : 0 ≤ r) (hb : r ≤ (U : ℝ))
    (hf : ∀ t : ℚ, 0 < t → (flag t = true ↔ r < (t : ℝ))) :
    expansion U flag = r :=
  (expansion_sum U flag hU r hr hb hf).tsum_eq


end OMA.S_minc_sinkhorn_real_van_der_waerden_radius
namespace OMA.S_minc_sinkhorn_real_van_der_waerden_radius
open Filter Topology

/-- A negative interior minimum cannot be arbitrarily close to zero for these coefficients.
Its negative reciprocal is a root of the leading polynomial of the pencil. -/
theorem minimum_gap {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℚ)
    (hbound : ∀ y : σ → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) → 0 ≤ MvPolynomial.aeval y P)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hneg : MvPolynomial.aeval x P < 0) :
    ∃ y : σ → ℝ, (∀ i, |y i| ≤ 1) ∧
      MvPolynomial.aeval y P < -(1 / (rootCap (eliminant P) : ℝ)) := by
  let S := {y : σ → ℝ | ∀ i, |y i| ≤ 1}
  have hc : IsCompact S := critical_cube_compact
  obtain ⟨a, ha, hma⟩ := hc.exists_isMinOn ⟨x, hx⟩ (critical_continuous P).continuousOn
  let m : ℝ := MvPolynomial.aeval a P
  have hmin : ∀ y : σ → ℝ, (∀ i, |y i| ≤ 1) → m ≤ MvPolynomial.aeval y P :=
    isMinOn_iff.mp hma
  have hm : m < 0 := (hmin x hx).trans_lt hneg
  obtain ⟨w, hw, hd⟩ := critical_seq P (orderD P) m hm hmin ⟨a, ha, rfl⟩ hbound
  let z := fun k : ℕ => -(1 / MvPolynomial.aeval (w k) P)
  have hz : Tendsto z atTop (𝓝 (-(1/m))) :=
    (tendsto_const_nhds.div hw hm.ne).neg
  refine ⟨a, ha, rootCap_gap (eliminant P) (eliminant_ne P) m hm ?_⟩
  apply leading_limit (pencil P).det z _ hz
  filter_upwards [hd, hw.eventually (gt_mem_nhds hm)] with k hk he
  apply specAt_zero P (w k) (k : ℝ) (z k) hk
  have hne : MvPolynomial.aeval (w k) P ≠ 0 := ne_of_lt he
  exact (neg_mul _ _).trans (congrArg Neg.neg (div_mul_cancel₀ 1 hne))

theorem signCriterion {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℚ)
    (hbound : ∀ y : σ → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) → 0 ≤ MvPolynomial.aeval y P) :
    detects P (rootCap (eliminant P)) ↔
      ∃ x : σ → ℝ, (∀ i, |x i| ≤ 1) ∧ MvPolynomial.aeval x P < 0 := by
  refine ⟨detects_sound P _, ?_⟩
  rintro ⟨x, hx, hp⟩
  obtain ⟨y, hy, hg⟩ := minimum_gap P hbound x hx hp
  exact detects_complete P _ (rootCap_pos _) y hy hg

theorem beyond_iff {n : ℕ} (hn : 5 ≤ n) (t : ℚ) (ht : 0 < t) :
    beyond n t = true ↔ ∃ A : Matrix (Fin n) (Fin n) ℝ,
      Good A ∧ distSq A ≤ (t : ℝ) ^ 2 ∧ A.permanent < center n := by
  unfold beyond
  rw [decide_eq_true_eq, signCriterion _ (fun _ hx hb => (test_boundary hx hb).ge)]
  constructor
  · rintro ⟨x, hx, hp⟩
    exact test_sound hn ht hx hp
  · rintro ⟨A, h, hd, hp⟩
    exact test_complete hn ht (bad_strict hn h (by exact_mod_cast ht.le) hd hp)

theorem safe_upper {n : ℕ} {r : ℝ} (hr : r ∈ safe n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Good A) (hp : A.permanent < center n) :
    r ≤ Real.sqrt (distSq A) := by
  have hsq : r ^ 2 < distSq A := lt_of_not_ge fun h => hp.not_ge (hr.2 A hA h)
  exact (Real.le_sqrt hr.1 (bad_positive_distSq hp).le).mpr hsq.le

theorem safe_maximum (n : ℕ) (hn : 5 ≤ n) :
    ∃ r : ℝ, IsGreatest (safe n) r ∧ r ≤ 10 * (n : ℝ) := by
  have hs : (safe n).Nonempty := by
    refine ⟨0, le_rfl, fun A _ hd => le_of_not_gt fun hp => ?_⟩
    rw [zero_pow (by decide : 2 ≠ 0)] at hd
    exact (bad_positive_distSq hp).not_ge hd
  obtain ⟨A, hA, hd, hp⟩ := bad_exists n hn
  have hu : ∀ r ∈ safe n, r ≤ 10 * (n : ℝ) := fun _ hr =>
    (safe_upper hr hA hp).trans ((Real.sqrt_le_iff).mpr ⟨by positivity, hd⟩)
  have hu' : BddAbove (safe n) := ⟨_, hu⟩
  have hz : 0 ≤ sSup (safe n) := by
    obtain ⟨a, ha⟩ := hs
    exact ha.1.trans (le_csSup hu' ha)
  refine ⟨sSup (safe n), ⟨⟨hz, ?_⟩, fun _ h => le_csSup hu' h⟩, csSup_le hs hu⟩
  intro B hB hb
  apply le_of_not_gt
  intro hlow
  obtain ⟨C, hC, hc, hbad⟩ := bad_strict hn hB hz hb hlow
  have hle : sSup (safe n) ≤ Real.sqrt (distSq C) :=
    csSup_le hs fun _ hr => safe_upper hr hC hbad
  exact hc.not_ge ((Real.le_sqrt hz (bad_positive_distSq hbad).le).mp hle)

theorem beyond_sharp {n : ℕ} (hn : 5 ≤ n) {r : ℝ} (hr : IsGreatest (safe n) r)
    (t : ℚ) (ht : 0 < t) : beyond n t = true ↔ r < (t : ℝ) := by
  rw [beyond_iff hn t ht]
  constructor
  · rintro ⟨A, h, hd, hp⟩
    refine lt_of_not_ge fun hle => hp.not_ge (hr.1.2 A h (hd.trans ?_))
    exact pow_le_pow_left₀ (by exact_mod_cast ht.le) hle _
  · intro h
    by_contra! hc
    apply h.not_ge
    apply hr.2
    refine ⟨by exact_mod_cast ht.le, fun A hA hd => ?_⟩
    exact hc A hA hd

/-- The series is sharp and k finite rational steps give a certified interval. -/
theorem series_certificate (n : ℕ) (hn : 5 ≤ n) :
    IsGreatest (safe n) (radiusSeries n) ∧
      ∀ k : ℕ, (stepSum (10 * (n : ℚ)) (beyond n) k : ℝ) ≤ radiusSeries n ∧
        radiusSeries n ≤ (stepSum (10 * (n : ℚ)) (beyond n) k : ℝ) + 10 * (n : ℝ) / 2 ^ k := by
  obtain ⟨r, hr, hb⟩ := safe_maximum n hn
  have hU : 0 < 10 * (n : ℚ) := by
    have : 0 < n := by omega
    positivity
  have hub : r ≤ ((10 * (n : ℚ) : ℚ) : ℝ) := by simpa using hb
  have htest := beyond_sharp hn hr
  have he : radiusSeries n = r := expansion_eq _ _ hU r hr.1.1 hub htest
  rw [he]
  exact ⟨hr, fun k => by simpa using expansion_bracket _ _ hU r hr.1.1 hub htest k⟩

end OMA.S_minc_sinkhorn_real_van_der_waerden_radius

open OMA.S_minc_sinkhorn_real_van_der_waerden_radius

theorem OMA.solution : type_of% @OMA.S_minc_sinkhorn_real_van_der_waerden_radius.main := by
  intro n hn
  exact (series_certificate n hn).1
