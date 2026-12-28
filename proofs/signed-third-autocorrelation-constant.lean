import OMAStatements.S_signed_third_autocorrelation_constant

noncomputable section
open MeasureTheory
namespace OMA.S_signed_third_autocorrelation_constant

def box (δ : ℝ) : ℝ → ℝ :=
  (Set.Icc 0 δ).indicator (fun _ : ℝ => 1/δ)

def step {N : ℕ} (a w : ℝ) (v : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, (Set.Ico (a + (i.val : ℝ)*w) (a + ((i.val : ℝ)+1)*w)).indicator (fun _ : ℝ => v i) x

def knot {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i.val+j.val=k then v i*v j else 0

/- On a uniform grid the exact supremum is determined by coefficients of a polynomial square. -/
theorem step_props {N : ℕ} (a w : ℝ) (hw : 0 < w) (v : Fin N → ℝ) :
    Integrable (step a w v) ∧ Supp (step a w v) a (a + (N:ℝ)*w) ∧
      (∫ x, step a w v x) = w * ∑ i, v i := by
  let F (i : Fin N) := (Set.Ico (a + (i.val : ℝ) * w) (a + ((i.val : ℝ) + 1) * w)).indicator
    (fun _ : ℝ => v i)
  have hi (i : Fin N) : Integrable (F i) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  refine ⟨integrable_finsetSum Finset.univ (f := F) (fun i _ => hi i), ?_, ?_⟩
  · intro x hx
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro h
    apply hx
    have hiN : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) h.1,
      le_trans h.2.le (add_le_add_right (mul_le_mul_of_nonneg_right hiN hw.le) a)⟩
  · change (∫ x, ∑ i, F i x) = _
    rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold F
    rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul,
      Real.volume_real_Ico_of_le (by linarith)]
    ring

noncomputable def tent (w t : ℝ) : ℝ := max (w - |t|) 0

theorem conv_ico_pair (a b w s t x : ℝ) :
    Integrable (fun y =>
      (Set.Ico a (a+w)).indicator (fun _ : ℝ => s) y *
      (Set.Ico b (b+w)).indicator (fun _ : ℝ => t) (x-y)) ∧
    (∫ y, (Set.Ico a (a+w)).indicator (fun _ : ℝ => s) y *
      (Set.Ico b (b+w)).indicator (fun _ : ℝ => t) (x-y)) =
      tent w (x - (a + b + w)) * (s*t) := by
  let D := Set.Ico a (a+w) ∩ Set.Ioc (x-(b+w)) (x-b)
  have hm : MeasurableSet D := measurableSet_Ico.inter measurableSet_Ioc
  have hD : (fun y => (Set.Ico a (a+w)).indicator (fun _ : ℝ => s) y *
      (Set.Ico b (b+w)).indicator (fun _ : ℝ => t) (x-y)) =
      D.indicator (fun _ : ℝ => s*t) := by
    funext y
    have hy : x-y ∈ Set.Ico b (b+w) ↔ y ∈ Set.Ioc (x-(b+w)) (x-b) := by
      simp only [Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp only [D, Set.indicator_apply, Set.mem_inter_iff, hy]
    split_ifs <;> simp_all
  rw [hD]
  refine ⟨(integrable_indicator_iff hm).mpr (integrableOn_const ?_), ?_⟩
  · exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ico_lt_top).ne
  · rw [integral_indicator_const _ hm, smul_eq_mul]
    congr 1
    have hc : D =ᵐ[volume] (Set.Icc a (a+w) ∩ Set.Icc (x-(b+w)) (x-b) : Set ℝ) :=
      Ico_ae_eq_Icc.inter Ioc_ae_eq_Icc
    rw [measureReal_congr hc, Set.Icc_inter_Icc, Real.volume_real_Icc]
    unfold tent
    congr 1
    change min (a+w) (x-b) - max a (x-(b+w)) = _
    by_cases h : 0 ≤ x - (a + b + w)
    · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_neg (lt_of_not_ge h), min_eq_right (by linarith), max_eq_left (by linarith)]
      ring

theorem sum_knot {N : ℕ} (v : Fin N → ℝ) (F : ℕ → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, F (i.val + j.val) * (v i * v j)) =
      ∑ k ∈ Finset.range (2*N), F k * knot v k := by
  simp only [knot, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : i.val + j.val ∈ Finset.range (2*N) := Finset.mem_range.mpr (by omega)
  simp [mul_ite, Finset.sum_ite_eq, h]

theorem conv_step {N : ℕ} (a w : ℝ) (v : Fin N → ℝ) (x : ℝ) :
    conv (step a w v) (step a w v) x =
      ∑ k ∈ Finset.range (2*N), tent w (x - (2*a + ((k:ℝ)+1)*w)) * knot v k := by
  let L (i : Fin N) := a + (i.val : ℝ) * w
  let F (i : Fin N) := (Set.Ico (L i) (L i+w)).indicator (fun _ : ℝ => v i)
  let G (i j : Fin N) (y : ℝ) := F i y * F j (x-y)
  have hstep (y : ℝ) : step a w v y = ∑ i, F i y := by
    simp [step, F, L, add_mul, add_assoc]
  have hpair (i j : Fin N) :
      Integrable (G i j) ∧ (∫ y, G i j y) = tent w (x - (L i + L j + w)) * (v i * v j) :=
    conv_ico_pair (L i) (L j) w (v i) (v j) x
  have hconv : conv (step a w v) (step a w v) x = ∫ y, ∑ i, ∑ j, G i j y := by
    simp only [conv, hstep, Finset.sum_mul]
    simp only [Finset.mul_sum, G]
  rw [hconv, integral_finsetSum _ (f := fun i y => ∑ j, G i j y)
    (fun i _ => integrable_finsetSum _ (fun j _ => (hpair i j).1)),
    ← sum_knot v (fun k => tent w (x - (2*a + ((k:ℝ)+1)*w)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hpair i j).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hpair i j).2]
  have he : L i + L j + w = 2*a + (((i.val+j.val : ℕ) : ℝ)+1)*w := by
    rw [Nat.cast_add]
    dsimp [L]
    ring
  rw [he]

theorem conv_step_continuous {N : ℕ} (a w : ℝ) (v : Fin N → ℝ) :
    Continuous (conv (step a w v) (step a w v)) := by
  have he : conv (step a w v) (step a w v) =
      fun x => ∑ k ∈ Finset.range (2*N), tent w (x - (2*a + ((k:ℝ)+1)*w)) * knot v k :=
    funext (conv_step a w v)
  rw [he]
  apply continuous_finsetSum
  intro k _
  exact ((continuous_const.sub (continuous_id.sub continuous_const).abs).max
    continuous_const).mul continuous_const

theorem conv_knot {N : ℕ} (a w : ℝ) (hw : 0 < w) (v : Fin N → ℝ) (k : Fin (2*N)) :
    conv (step a w v) (step a w v) (2*a + ((k.val:ℝ)+1)*w) = w * knot v k.val := by
  rw [conv_step, Finset.sum_eq_single_of_mem k.val (Finset.mem_range.mpr k.isLt)]
  · simp [tent, hw.le]
  · intro m _ hm
    have hsep : w ≤ |2*a + ((k.val:ℝ)+1)*w - (2*a + ((m:ℝ)+1)*w)| := by
      rcases lt_or_gt_of_ne hm with h|h
      · have h' : (m:ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
        apply le_trans _ (le_abs_self _)
        linarith [mul_le_mul_of_nonneg_right h' hw.le]
      · have h' : (k.val:ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
        apply le_trans _ (neg_le_abs _)
        linarith [mul_le_mul_of_nonneg_right h' hw.le]
    rw [tent, max_eq_right (sub_nonpos.mpr hsep), zero_mul]

noncomputable def tentRamp (w t : ℝ) : ℝ := max (min t w) 0

theorem tent_ramp (w t : ℝ) (hw : 0 < w) : tent w t = tentRamp w (t+w) - tentRamp w t := by
  unfold tent tentRamp
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht, min_eq_right (show w ≤ t+w by linarith), max_eq_left hw.le,
      max_eq_left (le_min ht hw.le)]
    rcases le_total t w with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
  · rw [abs_of_nonpos ht, min_eq_left (show t+w ≤ w by linarith),
      min_eq_left (ht.trans hw.le), max_eq_right ht, sub_zero, sub_neg_eq_add, add_comm t w]

theorem tents_sum_le (a w x : ℝ) (hw : 0 < w) (n : ℕ) :
    (∑ k ∈ Finset.range n, tent w (x - (2*a + ((k:ℝ)+1)*w))) ≤ w := by
  let A (k : ℕ) := tentRamp w (x - (2*a + (k:ℝ)*w))
  have htel (k : ℕ) : tent w (x - (2*a + ((k:ℝ)+1)*w)) = A k - A (k+1) := by
    unfold A
    rw [tent_ramp _ _ hw, Nat.cast_succ]
    have h : x - (2*a + ((k:ℝ)+1)*w) + w = x - (2*a + (k:ℝ)*w) := by ring
    rw [h]
  simp only [htel, Finset.sum_range_sub']
  exact (sub_le_self _ (le_max_right _ _)).trans (max_le (min_le_right _ _) hw.le)

theorem step_iff {N : ℕ} (a w : ℝ) (hw : 0 < w) (v : Fin N → ℝ)
    (M : ℝ) (hM : 0 ≤ M) :
    Bound (step a w v) M ↔ ∀ k : Fin (2*N), w * |knot v k.val| ≤ M := by
  constructor
  · intro h k
    have hcl : IsClosed {x | |conv (step a w v) (step a w v) x| ≤ M} :=
      isClosed_le (conv_step_continuous a w v).abs continuous_const
    have hall (x : ℝ) : |conv (step a w v) (step a w v) x| ≤ M := by
      have hd : Dense {x | |conv (step a w v) (step a w v) x| ≤ M} :=
        Measure.dense_of_ae h
      exact hcl.closure_subset_iff.mpr (Set.Subset.refl _) (hd x)
    have hk := hall (2*a + ((k.val:ℝ)+1)*w)
    rwa [conv_knot a w hw v k, abs_mul, abs_of_pos hw] at hk
  · intro h
    apply Filter.Eventually.of_forall
    intro x
    rw [conv_step]
    let T (k : ℕ) := tent w (x - (2*a + ((k:ℝ)+1)*w))
    have ht (k : ℕ) : 0 ≤ T k := le_max_right _ _
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply le_of_mul_le_mul_left _ hw
    calc
      w * ∑ k ∈ Finset.range (2*N), |T k * knot v k| ≤
          ∑ k ∈ Finset.range (2*N), T k * M := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_of_nonneg (ht k), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h ⟨k, Finset.mem_range.mp hk⟩) (ht k)
      _ ≤ w * M := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (tents_sum_le a w x hw (2*N)) hM


def heights {p : ℕ} (z : Word p) (i : Fin (cells p)) : ℝ :=
  (digit z i : ℝ) / (2 * (p : ℝ)^2)

/- Sample at left endpoints and round signed heights to multiples of 1/(2 p²). -/
theorem digit_round (p : ℕ) (hp : 0 < p) (v : Fin (cells p) → ℝ)
    (hv : ∀ i, |v i| ≤ 2 * (p : ℝ)) :
    ∃ z : Word p, ∀ i, |heights z i - v i| ≤ 1 / (2 * (p : ℝ)^2) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  let a : Fin (cells p) → ℤ := fun i => ⌊v i * (2 * (p : ℝ)^2)⌋
  have bounds (i) : -(4 * (p : ℤ)^3) ≤ a i ∧ a i ≤ 4 * (p:ℤ)^3 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hv i)
    constructor
    · apply Int.le_floor.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (p:ℝ))]
    · have h : (a i : ℝ) ≤ ((4 * (p:ℤ)^3 : ℤ) : ℝ) := by
        refine (Int.floor_le _).trans ?_
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (p:ℝ))]
      exact_mod_cast h
  let z : Word p := fun i =>
    ⟨(a i + 4 * (p:ℤ)^3).toNat, by
      have hi := (bounds i).2
      have he : (8 * (p:ℤ)^3 : ℤ) = ((8 * p^3 : ℕ):ℤ) := by push_cast; rfl
      have he' : (a i + 4 * (p:ℤ)^3) ≤ 8 * (p:ℤ)^3 := by linarith
      omega⟩
  refine ⟨z, fun i => ?_⟩
  have hz : digit z i = a i := by
    have hi := (bounds i).1
    simp only [digit,z,Int.toNat_of_nonneg (show 0 ≤ a i + 4 * (p:ℤ)^3 by linarith)]
    ring
  rw [heights, hz, div_sub' (by positivity : (2:ℝ) * p^2 ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ) * p^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  dsimp only [a]
  constructor <;> linarith [Int.floor_le (v i * (2 * (p:ℝ)^2)),
    Int.lt_floor_add_one (v i * (2 * (p:ℝ)^2))]

theorem step_eval {N : ℕ} (a w : ℝ) (hw : 0 < w) (v : Fin N → ℝ)
    (x : ℝ) (hxa : a ≤ x) (hxb : x < a + N*w) :
    ∃ i : Fin N, step a w v x = v i ∧ |(a + (i.val:ℝ)*w) - x| ≤ w := by
  have hx : 0 ≤ (x-a)/w := div_nonneg (sub_nonneg.mpr hxa) hw.le
  let i : Fin N := ⟨⌊(x-a)/w⌋₊, (Nat.floor_lt hx).mpr ((div_lt_iff₀ hw).mpr (by linarith))⟩
  have h₁ : (i.val:ℝ)*w ≤ x-a := (le_div_iff₀ hw).mp (Nat.floor_le hx)
  have h₂ : x-a < ((i.val:ℝ)+1)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  refine ⟨i, ?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  unfold step
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Set.indicator_of_mem (Set.mem_Ico.mpr ⟨by linarith, by linarith⟩) _
  · intro j _ hne
    apply Set.indicator_of_notMem
    rintro ⟨hl,hu⟩
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hn : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hlt)
      linarith [mul_le_mul_of_nonneg_right hn hw.le]
    · have hn : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hgt)
      linarith [mul_le_mul_of_nonneg_right hn hw.le]


theorem step_round (p : ℕ) (hp : 0 < p) (a w : ℝ) (hw : 0 < w)
    (hw' : (8 * (p:ℝ)^4) * w ≤ 1) (g : ℝ → ℝ)
    (hs : Supp g a (a + (cells p:ℝ) * w)) (hb : ∀ x, |g x| ≤ 2 * p)
    (hl : ∀ x y, |g x - g y| ≤ (4 * (p:ℝ)^2)*|x-y|) :
    ∃ z : Word p, ∀ x, |step a w (heights z) x - g x| ≤ 1 / (p:ℝ)^2 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  obtain ⟨z,hz⟩ := digit_round p hp (fun i => g (a + (i.val:ℝ)*w)) (fun i => hb _)
  refine ⟨z, fun x => ?_⟩
  have hw₁ : (4 * (p:ℝ)^2)*w ≤ 1 / (2 * (p:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hw₂ : 1 / (2 * (p:ℝ)^2) + 1 / (2 * (p:ℝ)^2) = 1 / (p:ℝ)^2 := by field_simp; ring
  by_cases hx : x ∈ Set.Ico a (a + (cells p:ℝ)*w)
  · obtain ⟨i,hi,hd⟩ := step_eval a w hw (heights z) x hx.1 hx.2
    rw [hi, ←hw₂]
    exact (abs_sub_le _ (g (a + (i.val:ℝ)*w)) _).trans
      (add_le_add (hz i) ((hl _ _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans hw₁)))
  have he : step a w (heights z) x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    rintro ⟨hu,hv⟩
    apply hx
    have hle : (i.val:ℝ) + 1 ≤ cells p := by exact_mod_cast (show i.val+1 ≤ cells p from i.isLt)
    exact ⟨by linarith [show (0:ℝ) ≤ i.val*w by positivity],
      by linarith [mul_le_mul_of_nonneg_right hle hw.le]⟩
  rw [he]
  by_cases hy : x ∈ Set.Icc a (a + (cells p:ℝ)*w)
  · have hx' : a + (cells p:ℝ)*w ≤ x := le_of_not_gt (fun h => hx ⟨hy.1,h⟩)
    have hg : g (x+w) = 0 := hs _ (fun h => by linarith [h.2])
    have hd := hl (x+w) x
    rw [hg, add_sub_cancel_left, abs_of_pos hw] at hd
    rw [←hw₂]
    exact (hd.trans hw₁).trans (le_add_of_nonneg_right (by positivity))
  · rw [hs x hy, sub_zero, abs_zero]
    positivity


/- Three one-sided averages enlarge the interval by 3δ and preserve the convolution bound. -/
theorem sm_box_integrable (δ : ℝ) : Integrable (box δ) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact integrableOn_const measure_Icc_lt_top.ne

theorem sm_box_mass {δ : ℝ} (hd : 0 < δ) : (∫ x, box δ x) = 1 := by
  rw [box, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hd.le]
  simp [smul_eq_mul, hd.ne']

theorem sm_conv_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (conv f g) :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg

theorem sm_conv_integral {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, conv f g x) = (∫ x, f x) * ∫ x, g x :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem sm_conv_comm (f g : ℝ → ℝ) : conv f g = conv g f := by
  funext x
  have he : conv f g x = ∫ y, f (x - y) * g y :=
    convolution_mul_swap (μ := volume) (f := f) (g := g)
  rw [he, conv]
  simp_rw [mul_comm (g _)]

theorem sm_conv_assoc {f g k : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hk : Integrable k) : conv (conv f g) k =ᵐ[volume] conv f (conv g k) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have he := hf.norm.ae_convolution_exists L (hg.norm.integrable_convolution L hk.norm)
  filter_upwards [he] with x hx
  exact convolution_assoc L L L L (fun a b c => mul_assoc a b c)
    hf.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable
    (hf.ae_convolution_exists L hg) (hg.norm.ae_convolution_exists L hk.norm) hx

theorem sm_conv_square {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    conv (conv f g) (conv f g) =ᵐ[volume] conv (conv (conv f f) g) g := by
  have hfg := sm_conv_integrable hf hg
  have he : conv (conv f g) f =ᵐ[volume] conv (conv f f) g := by
    rw [sm_conv_comm (conv f g) f]
    exact (sm_conv_assoc hf hf hg).symm
  apply (sm_conv_assoc hfg hf hg).symm.trans
  have he' : conv (conv (conv f g) f) g = conv (conv (conv f f) g) g :=
    convolution_congr (ContinuousLinearMap.mul ℝ ℝ) he (Filter.EventuallyEq.refl _ _)
  rw [he']

theorem sm_avg {δ : ℝ} (hd : 0 < δ) (f : ℝ → ℝ) (x : ℝ) :
    conv f (box δ) x = (∫ t in (x - δ)..x, f t) / δ := by
  have he : (fun y => f y * box δ (x - y)) =
      (Set.Icc (x-δ) x).indicator (fun y => f y / δ) := by
    funext y
    have hs : x-y ∈ Set.Icc 0 δ ↔ y ∈ Set.Icc (x-δ) x := by
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ Set.Icc (x-δ) x
    · rw [box, Set.indicator_of_mem (hs.mpr hy), Set.indicator_of_mem hy]
      ring
    · rw [box, Set.indicator_of_notMem (mt hs.mp hy), Set.indicator_of_notMem hy, mul_zero]
  rw [conv, he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    integral_div, intervalIntegral.integral_of_le (sub_le_self _ hd.le)]

theorem sm_avg_le {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ᵐ t : ℝ, |f t| ≤ C) (x : ℝ) : |conv f (box δ) x| ≤ C := by
  have he : ‖∫ t in (x-δ)..x, f t‖ ≤ C * |x - (x - δ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (hf.mono fun t ht _ => by rwa [Real.norm_eq_abs])
  rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hd] at he
  rw [sm_avg hd, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact he

theorem sm_bound {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℝ} (hf : Integrable f) {M : ℝ}
    (h : Bound f M) : Bound (conv f (box δ)) M := by
  have h1 : ∀ᵐ x : ℝ, |conv (conv f f) (box δ) x| ≤ M :=
    Filter.Eventually.of_forall (sm_avg_le hd h)
  filter_upwards [sm_conv_square hf (sm_box_integrable δ)] with x hx
  rw [hx]
  exact sm_avg_le hd h1 x

theorem sm_lipschitz {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℝ} (hf : Integrable f)
    (hb : ∀ t, |f t| ≤ 2 / δ) (x y : ℝ) :
    |conv f (box δ) x - conv f (box δ) y| ≤ (4 / δ^2) * |x - y| := by
  have he (a b : ℝ) : |∫ t in a..b, f t| ≤ (2 / δ) * |b - a| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [Real.norm_eq_abs]
      exact hb t
  rw [sm_avg hd, sm_avg hd, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd,
    intervalIntegral.integral_interval_sub_interval_comm
      hf.intervalIntegrable hf.intervalIntegrable hf.intervalIntegrable]
  apply (abs_sub _ _).trans
  apply (add_le_add (he (x - δ) (y - δ)) (he x y)).trans
  rw [sub_sub_sub_cancel_right, abs_sub_comm y x]
  field_simp
  linarith

theorem sm_support {δ a b : ℝ} {f : ℝ → ℝ} (hf : Supp f a b) :
    Supp (conv f (box δ)) a (b + δ) := by
  intro x hx
  have hz : (fun y => f y * box δ (x - y)) = fun _ => (0 : ℝ) := by
    funext y
    by_cases hy : y ∈ Set.Icc a b
    · have hxy : x - y ∉ Set.Icc 0 δ := by
        intro h
        apply hx
        exact ⟨by linarith [hy.1, h.1], by linarith [hy.2, h.2]⟩
      rw [box, Set.indicator_of_notMem hxy, mul_zero]
    · rw [hf y hy, zero_mul]
  rw [conv, hz, integral_zero]

theorem smooth (f : ℝ → ℝ) (hf : Integrable f) (hs : Supp f (-1/4) (1/4))
    (hi : (∫ x, f x) = 1) (M : ℝ) (h : Bound f M) (δ : ℝ) (hd : 0 < δ)
    (hb : ∀ x, |conv (conv f (box δ)) (box δ) x| ≤ 2 / δ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ Supp g (-1/4) (1/4 + 3*δ) ∧ (∫ x, g x) = 1 ∧
      Bound g M ∧ (∀ x, |g x| ≤ 2/δ) ∧ (∀ x y, |g x - g y| ≤ (4/δ^2)*|x-y|) := by
  have hδ := sm_box_integrable δ
  have hf1 := sm_conv_integrable hf hδ
  have hf2 := sm_conv_integrable hf1 hδ
  have hf3 := sm_conv_integrable hf2 hδ
  refine ⟨_, hf3, ?_, ?_, sm_bound hd hf2 (sm_bound hd hf1 (sm_bound hd hf h)),
    sm_avg_le hd (Filter.Eventually.of_forall hb), sm_lipschitz hd hf2 hb⟩
  · rw [show (1:ℝ)/4 + 3*δ = 1/4 + δ + δ + δ by ring]
    exact sm_support (sm_support (sm_support hs))
  · rw [sm_conv_integral hf2 hδ, sm_conv_integral hf1 hδ, sm_conv_integral hf hδ,
      sm_box_mass hd, hi]
    ring


/- An L¹ estimate on f alone would depend on cancellation. Instead exploit the identity
‖rev f * B‖₂² = ‖f * B‖₂² for B = f * box δ, proved by convolution adjointness. -/
theorem sf_integrand {C : ℝ} (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (hb : ∀ x, |g x| ≤ C) (_hC : 0 ≤ C) (t : ℝ) :
    Integrable (fun x => f x * g (t-x)) := by
  apply hf.mul_bdd (hg.comp_sub_left t).aestronglyMeasurable (c := C)
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _

theorem sf_assoc {f g k : ℝ → ℝ} {C : ℝ} (hf : Integrable f) (hg : Integrable g)
    (hk : Integrable k) (hkb : ∀ x, |k x| ≤ C) :
    conv (conv f g) k = conv f (conv g k) := by
  funext t
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine convolution_assoc' L L L L (fun a b c => mul_assoc a b c) (x₀ := t)
    (hf.ae_convolution_exists L hg) (hg.ae_convolution_exists L hk) ?_
  have hi := (hf.convolution_integrand L hg).mul_bdd
    (hk.comp_sub_left t).aestronglyMeasurable.comp_fst (c := C)
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hkb _)
  refine hi.congr (Filter.Eventually.of_forall ?_)
  intro p
  exact mul_assoc _ _ _

theorem sf_rev (f g : ℝ → ℝ) :
    conv f (fun x => g (-x)) = fun t => conv (fun x => f (-x)) g (-t) := by
  funext t
  unfold conv
  rw [← integral_neg_eq_self (fun y => f y * g (-(t-y))) volume]
  simp only [neg_neg, neg_add, sub_eq_add_neg]

theorem sf_adj {f g h : ℝ → ℝ} {C : ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) (hb : ∀ x, |h x| ≤ C) :
    (∫ x, conv f g x * h x) = ∫ x, g x * conv (fun y => f (-y)) h x := by
  have hpair (a b : ℝ → ℝ) : (∫ x, a x * b x) = conv a (fun t => b (-t)) 0 := by
    simp only [conv, zero_sub, neg_neg]
  rw [hpair (conv f g) h, hpair g _, sm_conv_comm f g,
    sf_assoc hg hf hh.comp_neg (fun x => hb (-x)), sf_rev f h]

theorem sf_sup {f g : ℝ → ℝ} {C : ℝ} (hf : Integrable f) (hb : ∀ x, |g x| ≤ C) (x : ℝ) :
    |conv f g x| ≤ (∫ y, |f y|) * C := by
  unfold conv
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg ?_ (hf.abs.mul_const C) ?_)
  · exact Filter.Eventually.of_forall fun y => abs_nonneg _
  · filter_upwards with y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem sf_square_integrable {f : ℝ → ℝ} {C : ℝ} (hf : Integrable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x ^ 2) := by
  simp only [sq]
  refine hf.mul_bdd hf.aestronglyMeasurable (c := C) ?_
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _

theorem sf_square_bound {f : ℝ → ℝ} {C : ℝ} (hf : Integrable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, f x ^ 2) ≤ (∫ x, |f x|) * C := by
  rw [← integral_mul_const]
  apply integral_mono (sf_square_integrable hf hb) (hf.abs.mul_const C)
  intro x
  dsimp
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem sf_conv_L1 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, |conv f g x|) ≤ (∫ x, |f x|) * ∫ x, |g x| := by
  rw [← sm_conv_integral hf.abs hg.abs]
  apply integral_mono (sm_conv_integrable hf hg).abs (sm_conv_integrable hf.abs hg.abs)
  intro x
  dsimp only [conv]
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp only [abs_mul]

theorem sf_support_sq {f : ℝ → ℝ} (hs : Supp f (-1/4) (1/4)) :
    Supp (conv f f) (-1/2) (1/2) := by
  intro x hx
  have hz (y : ℝ) : f y * f (x-y) = 0 := by
    by_cases hy : y ∈ Set.Icc (-1/4 : ℝ) (1/4)
    · have hy' : x-y ∉ Set.Icc (-1/4 : ℝ) (1/4) := by
        intro hz
        exact hx ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
      rw [hs _ hy', mul_zero]
    · rw [hs _ hy, zero_mul]
  simp only [conv, hz, integral_zero]

theorem sf_square_L1 {f : ℝ → ℝ} (hf : Integrable f) (hs : Supp f (-1/4) (1/4))
    {M : ℝ} (hM : M ≤ 3) (h : Bound f M) : (∫ x, |conv f f x|) ≤ 3 := by
  let I := Set.Icc (-1/2 : ℝ) (1/2)
  let J := I.indicator (fun _ : ℝ => (3 : ℝ))
  have hj : Integrable J := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have hji : (∫ x, J x) = 3 := by
    unfold J I
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
    norm_num
  rw [← hji]
  apply integral_mono_ae (sm_conv_integrable hf hf).abs hj
  filter_upwards [h] with x hx
  by_cases hi : x ∈ I
  · rw [show J x = 3 from Set.indicator_of_mem hi _]
    exact hx.trans hM
  · rw [show J x = 0 from Set.indicator_of_notMem hi _, sf_support_sq hs x hi, abs_zero]

theorem sf_box_bound {δ : ℝ} (hd : 0 < δ) (x : ℝ) : |box δ x| ≤ 1 / δ := by
  unfold box
  by_cases hx : x ∈ Set.Icc 0 δ
  · rw [Set.indicator_of_mem hx, abs_of_nonneg (by positivity)]
  · rw [Set.indicator_of_notMem hx, abs_zero]
    positivity

theorem sf_box_abs {δ : ℝ} (hd : 0 < δ) : (∫ x, |box δ x|) = 1 := by
  have hn (x) : 0 ≤ box δ x := by
    unfold box
    by_cases hx : x ∈ Set.Icc 0 δ
    · rw [Set.indicator_of_mem hx]
      positivity
    · rw [Set.indicator_of_notMem hx]
  simp only [abs_of_nonneg (hn _), sm_box_mass hd]

theorem sf_energy_reflect {f g : ℝ → ℝ} {C : ℝ}
    (hf : Integrable f) (hg : Integrable g) (hb : ∀ x, |g x| ≤ C) :
    (∫ x, conv (fun y => f (-y)) g x ^ 2) = ∫ x, conv f g x ^ 2 := by
  have hi := sm_conv_integrable hf hg
  have hi' := sm_conv_integrable hf.comp_neg hg
  simp only [sq]
  rw [sf_adj hf.comp_neg hg hi' (sf_sup hf.comp_neg hb),
    sf_adj hf hg hi (sf_sup hf hb)]
  simp only [neg_neg]
  rw [← sf_assoc hf hf.comp_neg hg hb, sm_conv_comm f (fun y => f (-y)),
    sf_assoc hf.comp_neg hf hg hb]

theorem sf_young {u v : ℝ → ℝ} (hu : Integrable (fun x => u x ^ 2))
    (hv : Integrable (fun x => v x ^ 2)) (a : ℝ) (ha : 0 ≤ a) :
    2 * a * |∫ x, u x * v x| ≤ a^2 * (∫ x, u x ^ 2) + ∫ x, v x ^ 2 := by
  have hpos : 0 ≤ 2 * a := by positivity
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hpos).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu.const_mul _) hv]
  refine integral_mono_of_nonneg ?_ ((hu.const_mul _).add hv) ?_
  · exact Filter.Eventually.of_forall fun x => mul_nonneg hpos (abs_nonneg _)
  · filter_upwards with x
    simp only [abs_mul]
    have hs := sq_nonneg (a * |u x| - |v x|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hs
    linarith only [hs]

theorem sf_box_square {δ : ℝ} (hd : 0 < δ) : (∫ x, box δ x ^ 2) ≤ 1/δ := by
  have he := sf_square_bound (sm_box_integrable δ) (sf_box_bound hd)
  rwa [sf_box_abs hd, one_mul] at he

theorem sf_double_square {f : ℝ → ℝ} (hf : Integrable f)
    (ha : (∫ x, |conv f f x|) ≤ 3) {δ : ℝ} (hd : 0 < δ) :
    (∫ x, conv f (conv f (box δ)) x ^ 2) ≤ 9 / δ := by
  have hb := sm_box_integrable δ
  have hi := sm_conv_integrable hf hf
  have hk : (∫ x, |conv (conv f f) (box δ) x|) ≤ 3 := by
    have h1 := sf_conv_L1 hi hb
    rw [sf_box_abs hd, mul_one] at h1
    exact h1.trans ha
  have ht (x : ℝ) : |conv (conv f f) (box δ) x| ≤ 3 * (1 / δ) :=
    (sf_sup hi (sf_box_bound hd) x).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [← sf_assoc hf hf hb (sf_box_bound hd)]
  refine (sf_square_bound (sm_conv_integrable hi hb) ht).trans ?_
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 3 * (1 / δ))).trans_eq ?_
  ring

theorem sf_single_square {f : ℝ → ℝ} (hf : Integrable f)
    (ha : (∫ x, |conv f f x|) ≤ 3) {δ : ℝ} (hd : 0 < δ) :
    (∫ x, conv f (box δ) x ^ 2) ≤ 3 / δ := by
  have hb := sm_box_integrable δ
  have hbb := sf_box_bound hd
  have hi := sm_conv_integrable hf hb
  have ht := sf_sup hf hbb
  have hc := sm_conv_integrable hf.comp_neg hi
  have hct := sf_sup hf.comp_neg ht
  have hC := (sf_energy_reflect hf hi ht).trans_le (sf_double_square hf ha hd)
  have hy := sf_young (sf_square_integrable hb hbb) (sf_square_integrable hc hct) 3 (by norm_num)
  rw [← sf_adj hf hb hi ht] at hy
  simp only [← sq] at hy
  have hb' := sf_box_square hd
  have he := le_abs_self (∫ x, conv f (box δ) x ^ 2)
  simp only [div_eq_mul_inv] at hC hb' ⊢
  linarith only [hy, hC, hb', he]

theorem double_average_bound (f : ℝ → ℝ) (hf : Integrable f) (hs : Supp f (-1/4) (1/4))
    (M : ℝ) (hM : M ≤ 3) (h : Bound f M) (δ : ℝ) (hd : 0 < δ) :
    ∀ x, |conv (conv f (box δ)) (box δ) x| ≤ 2 / δ := by
  intro t
  have hb := sm_box_integrable δ
  have ht := sf_box_bound hd
  have hi := sm_conv_integrable hf hb
  have hB := sf_single_square hf (sf_square_L1 hf hs hM h) hd
  have hb' := sf_box_square hd
  have hj : Integrable (fun x => box δ (t - x) ^ 2) :=
    (sf_square_integrable hb ht).comp_sub_left t
  have hy := sf_young (u := conv f (box δ)) (v := fun x => box δ (t - x))
    (sf_square_integrable hi (sf_sup hf ht)) hj 1 zero_le_one
  rw [integral_sub_left_eq_self (fun x => box δ x ^ 2) volume t] at hy
  change |∫ x, conv f (box δ) x * box δ (t - x)| ≤ 2 / δ
  simp only [div_eq_mul_inv] at hB hb' ⊢
  linarith only [hy, hB, hb']


/- Uniform perturbation on a support interval of length at most one. -/
theorem se_integral_le {a b C : ℝ} {f : ℝ → ℝ} (hlen : b - a ≤ 1) (hf : Supp f a b)
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) : |∫ x, f x| ≤ C := by
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  apply le_trans (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun x _ => by rw [Real.norm_eq_abs]; exact hb x))
  apply mul_le_of_le_one_right hC
  rw [Real.volume_real_Icc]
  exact max_le hlen zero_le_one

theorem se_product {p : ℝ} (hp : 0 < p) {g s : ℝ → ℝ}
    (hg : ∀ x, |g x| ≤ 2*p) (hs : ∀ x, |s x| ≤ 3*p)
    (he : ∀ x, |s x - g x| ≤ 1 / p^2) (x y : ℝ) :
    |s x * s y - g x * g y| ≤ 5/p := by
  rw [show s x * s y - g x * g y = (s x - g x) * s y + g x * (s y - g y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add (mul_le_mul (he x) (hs y) (abs_nonneg _) (by positivity))
    (mul_le_mul (hg x) (he y) (abs_nonneg _) (by positivity))).trans
  field_simp
  linarith

theorem perturb (p a b M : ℝ) (hp : 8 ≤ p) (hlen : b - a ≤ 1)
    (g s : ℝ → ℝ) (ig : Integrable g) (is' : Integrable s) (sg : Supp g a b) (ss : Supp s a b)
    (mg : (∫ x, g x) = 1) (bg : Bound g M) (hg : ∀ x, |g x| ≤ 2*p)
    (he : ∀ x, |s x - g x| ≤ 1 / p^2) :
    1 - 1 / p^2 ≤ (∫ x, s x) ∧ Bound s (M + 5/p) := by
  have hp0 : 0 < p := by linarith
  have hs : ∀ x, |s x| ≤ 3*p := by
    have h1 : 1 / p^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    intro x
    have h2 := abs_add_le (s x - g x) (g x)
    rw [sub_add_cancel] at h2
    linarith [hg x, he x]
  constructor
  · have hdiff : Supp (fun x => s x - g x) a b := by
      intro x hx
      simp only [ss x hx, sg x hx, sub_self]
    have hle := se_integral_le hlen hdiff (by positivity) he
    rw [integral_sub is' ig, mg] at hle
    linarith [(abs_le.mp hle).1]
  · filter_upwards [bg] with t ht
    have hdiff : Supp (fun x => s x * s (t-x) - g x * g (t-x)) a b := by
      intro x hx
      simp only [ss x hx, sg x hx, zero_mul, sub_self]
    have hle : |conv s s t - conv g g t| ≤ 5 / p := by
      rw [conv, conv, ← integral_sub (sf_integrand s s is' is' hs (by positivity) t)
        (sf_integrand g g ig ig hg (by positivity) t)]
      exact se_integral_le hlen hdiff (by positivity) (fun x => se_product hp0 hg hs he x (t-x))
    have hadd := abs_add_le (conv s s t - conv g g t) (conv g g t)
    rw [sub_add_cancel] at hadd
    linarith


/- Transfer the exact integer tests to the reals, accounting for dilation and normalization. -/
theorem passes_real {p : ℕ} (z : Word p) (j : ℕ) :
    passes z j ↔ (∑ i, (digit z i : ℝ)) ≠ 0 ∧ ∀ k : Fin (2 * cells p),
      2 * (p : ℝ) * (cells p:ℝ) * |knot (fun i => (digit z i : ℝ)) k.val| ≤
      (j : ℝ) * (∑ i, (digit z i : ℝ)) ^ 2 := by
  have h (k : ℕ) : knot (fun i => (digit z i : ℝ)) k = (squareCoeff z k : ℝ) := by
    simp [squareCoeff, knot]
  simp only [h, passes, ← Int.cast_sum]
  norm_cast

theorem approxQ_le (p : ℕ) (hp : 64 ≤ p) : (approxQ p : ℝ) ≤ 2 := by
  have hcd : (emptyLevels p).card ≤ 2*p := by
    simpa [emptyLevels] using
      Finset.card_filter_le (Finset.range (2*p)) (fun j => ¬ ∃ z : Word p, passes z j)
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold approxQ
  push_cast
  rw [div_le_iff₀ hp']
  exact_mod_cast hcd

theorem cutoff_arith (t M A : ℝ) (ht : 0 < t) (ht' : 64*t ≤ 1)
    (hM : 0 ≤ M) (hM' : M ≤ 3) (hA : 1 - t^2 ≤ A) :
    0 < A ∧ (1 + 6*t) * (M + 5*t) ≤ (M + 63*t) * A^2 := by
  have ht₂ : 64*t^2 ≤ t := by nlinarith
  have h : 0 < 1 - t^2 := by linarith
  have hA' : 0 < A := h.trans_le hA
  have hsq : 1 - 2*t^2 ≤ A^2 := by
    nlinarith [sq_nonneg (t^2), mul_self_le_mul_self h.le hA]
  refine ⟨hA', ?_⟩
  calc (1 + 6*t) * (M + 5*t)
    _ ≤ M + 24*t := by nlinarith
    _ ≤ M + 63*t - 8*t^2 := by linarith
    _ ≤ (M + 63*t) * (1 - 2*t^2) := by
      nlinarith [mul_le_mul_of_nonneg_right (show M + 63*t ≤ 4 by linarith) (sq_nonneg t)]
    _ ≤ (M + 63*t) * A^2 := mul_le_mul_of_nonneg_left hsq (by positivity)

theorem passes_scaled {p : ℕ} (hp : 0 < p) (z : Word p) (j : ℕ)
    (hne : 0 < ∑ i, heights z i)
    (h : ∀ k : Fin (2*cells p), 2 * (p:ℝ) * (cells p:ℝ) * |knot (heights z) k.val| ≤
      (j:ℝ) * (∑ i, heights z i)^2) : passes z j := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let d := 2 * (p:ℝ)^2
  have hd : 0 < d := by unfold d; positivity
  have hdig (i) : (digit z i : ℝ) = d * heights z i := by
    change _ = d * ((digit z i : ℝ) / d)
    field_simp
  apply (passes_real z j).mpr
  have hsum : (∑ i, (digit z i : ℝ)) = d * ∑ i, heights z i := by
    simp only [hdig, Finset.mul_sum]
  rw [hsum]
  refine ⟨by positivity, fun k => ?_⟩
  have hk : knot (fun i => (digit z i : ℝ)) k.val = d^2 * knot (heights z) k.val := by
    simp only [knot, Finset.mul_sum, hdig]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    split <;> ring
  rw [hk, abs_mul, abs_of_pos (by positivity : 0 < d^2)]
  linarith only [mul_le_mul_of_nonneg_left (h k) (sq_nonneg d)]

theorem level_bound (p : ℕ) (hp : 64 ≤ p) (w M : ℝ) (hw : 0 < w)
    (hlen : 2 * (cells p:ℝ) * w = 1 + 6 / (p:ℝ)) (hM : 0 ≤ M) (hM' : M ≤ 3)
    (z : Word p) (hm : 1 - 1/(p:ℝ)^2 ≤ w * ∑ i, heights z i)
    (hk : ∀ k : Fin (2 * cells p), w * |knot (heights z) k.val| ≤ M + 5/(p:ℝ)) :
    (approxQ p : ℝ) - 64 / (p:ℝ) ≤ M := by
  have hp0 : 0 < p := by omega
  have hp' : (0:ℝ) < p := by exact_mod_cast hp0
  have hp64 : (64:ℝ) ≤ p := by exact_mod_cast hp
  let t := 1 / (p:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : 64*t ≤ 1 := by unfold t; field_simp; linarith
  have one (c : ℝ) : c / p = c*t := by unfold t; ring
  rw [one] at hlen
  simp only [one] at hk
  have ht₂ : 1 / (p:ℝ)^2 = t^2 := by unfold t; rw [div_pow, one_pow]
  rw [ht₂] at hm
  obtain ⟨hpos,ha⟩ := cutoff_arith t M _ ht ht' hM hM' hm
  let d := ⌈(p:ℝ)*M + 63⌉₊
  have hsub : emptyLevels p ⊆ Finset.range d := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! hge
    have hj' : (p:ℝ) * (M + 63*t) ≤ j := by
      have he : (p:ℝ)*(M + 63*t) = (p:ℝ)*M + 63 := by unfold t; field_simp
      rw [he]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hge)
    apply (Finset.mem_filter.mp hj).2
    refine ⟨z, passes_scaled hp0 z j (pos_of_mul_pos_right hpos hw.le) ?_⟩
    intro k
    have hkw := mul_le_mul_of_nonneg_left (hk k) (show 0 ≤ 2 * (cells p:ℝ) * w by positivity)
    rw [hlen] at hkw
    have hmw := mul_le_mul_of_nonneg_left (hkw.trans ha) hp'.le
    have hjw := mul_le_mul_of_nonneg_right hj' (sq_nonneg (w * ∑ i, heights z i))
    apply le_of_mul_le_mul_left _ (show 0 < w^2 by positivity)
    rw [← hlen] at hmw
    linarith only [hmw, hjw]
  have hcd : ((emptyLevels p).card : ℝ) ≤ d := by
    exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))
  have hd : (d:ℝ) < (p:ℝ)*M + 63 + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold approxQ
  push_cast
  field_simp
  linarith



/- Approximate every normalized competitor, with no bound assumed on its L¹ norm. -/
theorem sl_word (p : ℕ) (hp : 64 ≤ p) (f : ℝ → ℝ)
    (hf : Integrable f) (hs : Supp f (-1/4) (1/4)) (hi : (∫ x, f x) = 1)
    (M : ℝ) (h : Bound f M) (hM : 0 ≤ M) (hM' : M ≤ 3) :
    ∃ w : ℝ, 0 < w ∧ 2 * (cells p:ℝ) * w = 1 + 6 / (p:ℝ) ∧
      ∃ z : Word p, 1 - 1/(p:ℝ)^2 ≤ w * ∑ i, heights z i ∧
        ∀ k : Fin (2 * cells p), w * |knot (heights z) k.val| ≤ M + 5/(p:ℝ) := by
  have hp₀ : 0 < p := by omega
  have hpr : (64:ℝ) ≤ p := by exact_mod_cast hp
  have hp8 : (8:ℝ) ≤ p := by linarith
  have hp' : (0:ℝ) < p := by exact_mod_cast hp₀
  have hc : (0:ℝ) < cells p := by unfold cells; positivity
  let w := ((1:ℝ)/2 + 3/p) / cells p
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : (cells p:ℝ) * w = 1/2 + 3/p := by
    unfold w
    rw [mul_div_cancel₀ _ hc.ne']
  have hw₂ : (cells p:ℝ) * w ≤ 1 := by
    rw [hw₁]
    have h₃ : (3:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp').mpr (by linarith)
    linarith
  refine ⟨w, hw, ?_, ?_⟩
  · rw [mul_assoc, hw₁]
    ring
  have hd : (0 : ℝ) < 1 / p := by positivity
  obtain ⟨g, ig, sg, mg, bg, hg, hl⟩ :=
    smooth f hf hs hi M h (1/p) hd (double_average_bound f hf hs M hM' h (1/p) hd)
  rw [show (1:ℝ)/4 + 3*(1/p) = -1/4 + (cells p:ℝ)*w by rw [hw₁]; ring] at sg
  rw [show (2:ℝ)/(1/p) = 2*p by field_simp] at hg
  rw [show (4:ℝ)/(1/p)^2 = 4*(p:ℝ)^2 by field_simp] at hl
  have hw₃ : 8 * (p:ℝ)^4 * w ≤ 1 := by
    simpa only [cells, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hw₂
  obtain ⟨z, hz⟩ := step_round p hp₀ (-1/4) w hw hw₃ g sg hg hl
  obtain ⟨is', ss, ms⟩ := step_props (-1/4) w hw (heights z)
  obtain ⟨hm, hk⟩ := perturb p (-1/4) (-1/4 + (cells p:ℝ)*w) M hp8 (by linarith)
    g (step (-1/4) w (heights z)) ig is' sg ss mg bg hg hz
  rw [ms] at hm
  exact ⟨z, hm, (step_iff _ _ hw _ _ (by positivity : 0 ≤ M + 5/(p:ℝ))).mp hk⟩

theorem sl_normalize {c : ℝ} (hc : c ≤ 2)
    (hu : ∀ g : ℝ → ℝ, Integrable g → Supp g (-1/4) (1/4) → (∫ x, g x) = 1 →
      ∀ M : ℝ, Bound g M → 0 ≤ M → M ≤ 3 → c ≤ M) :
    c ∈ admitted := by
  intro f hf hs M h
  have hM : 0 ≤ M := by
    obtain ⟨t, ht⟩ := Filter.Eventually.exists (show ∀ᵐ t, |conv f f t| ≤ M from h)
    exact (abs_nonneg _).trans ht
  let I := ∫ x, f x
  change c * I^2 ≤ M
  by_cases he : I = 0
  · simpa only [he, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using hM
  apply (le_div_iff₀ (sq_pos_of_ne_zero he)).mp
  by_cases hbig : M / I^2 ≤ 3
  · let g := fun x => I⁻¹ * f x
    have ig : Integrable g := hf.const_mul _
    have sg : Supp g (-1/4) (1/4) := by
      intro x hx
      simp only [g, hs _ hx, mul_zero]
    have mg : (∫ x, g x) = 1 := by
      rw [show g = fun x => I⁻¹ * f x from rfl, integral_const_mul]
      exact inv_mul_cancel₀ he
    have bg : Bound g (M / I^2) := by
      filter_upwards [h] with t ht
      have hconv : conv g g t = conv f f t / I^2 := by
        simp only [conv, g, div_eq_mul_inv, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall ?_)
        intro x
        ring
      rw [hconv, abs_div, abs_of_nonneg (sq_nonneg I)]
      exact div_le_div_of_nonneg_right ht (sq_nonneg _)
    exact hu g ig sg mg _ bg (div_nonneg hM (sq_nonneg _)) hbig
  · exact hc.trans ((by norm_num : (2:ℝ) ≤ 3).trans (le_of_not_ge hbig))

theorem level_lower (p : ℕ) (hp : 64 ≤ p) : (approxQ p : ℝ) - 64 / (p:ℝ) ∈ admitted := by
  refine sl_normalize ((sub_le_self _ (by positivity)).trans (approxQ_le p hp)) ?_
  intro f hf hs hi M h hM hM'
  obtain ⟨w, hw, hlen, z, hm, hk⟩ := sl_word p hp f hf hs hi M h hM hM'
  exact level_bound p hp w M hw hlen hM hM' z hm hk

/- Conversely each passing word gives a competitor on the original interval. -/
theorem su_step {c : ℝ} (hc : c ∈ admitted) {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (hv : ∑ i, v i ≠ 0)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k : Fin (2 * N), 2 * (N : ℝ) * |knot v k.val| ≤ r * (∑ i, v i)^2) :
    c ≤ r := by
  let w : ℝ := 1 / (2 * (N : ℝ))
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨hi, hs, hm⟩ := step_props (-1/4) w hw v
  have hw' : -1/4 + (N : ℝ)*w = 1/4 := by
    unfold w
    field_simp
    ring
  rw [hw'] at hs
  have hb : Bound (step (-1/4) w v) (r * (w * ∑ i, v i) ^ 2) := by
    apply (step_iff _ _ hw _ _ (mul_nonneg hr (sq_nonneg _))).mpr
    intro k
    unfold w
    field_simp
    linarith [h k]
  have he := hc _ hi hs _ hb
  rw [hm] at he
  exact le_of_mul_le_mul_right he (sq_pos_of_ne_zero (mul_ne_zero hw.ne' hv))

theorem su_two {c : ℝ} (hc : c ∈ admitted) : c ≤ 2 := by
  refine su_step hc (N := 1) (by decide) (fun _ => 1) (by simp) (by norm_num) ?_
  intro k
  simp only [knot, Fin.sum_univ_one, Nat.cast_one, mul_one, one_pow]
  split <;> norm_num

theorem su_card (p : ℕ) (hd : (emptyLevels p).card < 2*p) :
    ∃ j ≤ (emptyLevels p).card, ∃ z : Word p, passes z j := by
  by_contra! h
  have hs : Finset.range ((emptyLevels p).card + 1) ⊆ emptyLevels p := by
    intro j hj
    have hj' : j ≤ (emptyLevels p).card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj'.trans_lt hd),
      fun ⟨z,hz⟩ => h j hj' z hz⟩
  have hi := Finset.card_le_card hs
  rw [Finset.card_range] at hi
  omega

theorem su_pass {p j : ℕ} (hp : 0 < p) {c : ℝ} (hc : c ∈ admitted) (z : Word p)
    (hz : passes z j) : c ≤ (j : ℝ) / p := by
  obtain ⟨hv, hh⟩ := (passes_real z j).mp hz
  have hN : 0 < cells p := by unfold cells; positivity
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine su_step hc hN (fun i => (digit z i : ℝ)) hv (by positivity) ?_
  intro k
  rw [div_mul_eq_mul_div, le_div_iff₀ hp']
  linarith [hh k]

theorem level_upper (p : ℕ) (hp : 64 ≤ p) : ∀ c ∈ admitted, c ≤ (approxQ p : ℝ) := by
  intro c hc
  have h0 : 0 < p := by omega
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr h0
  rw [approxQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  by_cases hd : (emptyLevels p).card < 2*p
  · obtain ⟨j, hj, z, hz⟩ := su_card p hd
    exact (su_pass h0 hc z hz).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hp'.le)
  · apply (su_two hc).trans
    rw [le_div_iff₀ hp']
    exact_mod_cast le_of_not_gt hd

/- Absolute summability, an explicit error estimate and sharpness. -/
theorem signed_term_limit (c : ℝ)
    (hc : ∀ m : ℕ, c ≤ (term m : ℝ) ∧ (term m : ℝ) ≤ c + 1/(2:ℝ)^m) :
    Filter.Tendsto (fun m => (term m : ℝ)) Filter.atTop (nhds c) := by
  have hg := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).const_div_atTop
    (1 : ℝ)
  have hu : Filter.Tendsto (fun m : ℕ => c + 1/(2:ℝ)^m) Filter.atTop (nhds c) := by
    simpa only [add_zero] using hg.const_add c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun m => (hc m).1) (fun m => (hc m).2)

theorem signed_differences (c : ℝ)
    (hc : ∀ m : ℕ, c ≤ (term m : ℝ) ∧ (term m : ℝ) ≤ c + 1/(2:ℝ)^m) :
    HasSum (fun m : ℕ => ((term (m+1) - term m : ℚ) : ℝ)) (c - (term 0 : ℝ)) := by
  have ht : Summable (fun m : ℕ => ‖((term (m+1) - term m : ℚ) : ℝ)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
    intro m
    rw [Real.norm_eq_abs, Rat.cast_sub, one_div_pow, abs_le]
    have hpow : 1/(2:ℝ)^(m+1) ≤ 1/(2:ℝ)^m := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    constructor <;> linarith [(hc m).1, (hc m).2, (hc (m+1)).1, (hc (m+1)).2]
  apply (hasSum_iff_tendsto_nat_of_summable_norm ht).mpr
  simp only [Rat.cast_sub, Finset.sum_range_sub (fun n => (term n : ℝ))]
  exact (signed_term_limit c hc).sub_const _

theorem signed_series
    (U : ∀ p : ℕ, 64 ≤ p → ∀ c ∈ admitted, c ≤ (approxQ p : ℝ))
    (L : ∀ p : ℕ, 64 ≤ p → (approxQ p : ℝ) - 64/(p : ℝ) ∈ admitted) :
    IsGreatest admitted signedValue ∧
      (∀ m : ℕ, signedValue ≤ (term m : ℝ) ∧ (term m : ℝ) ≤ signedValue + 1/(2:ℝ)^m) := by
  have hn : admitted.Nonempty := ⟨_, L 64 (le_refl _)⟩
  have hb : BddAbove admitted := ⟨(approxQ 64 : ℝ), fun _ h => U 64 (le_refl _) _ h⟩
  have h64 (m : ℕ) : 64 ≤ 64 * 2 ^ m := by
    simpa only [mul_one] using Nat.mul_le_mul_left 64 (Nat.one_le_two_pow (n := m))
  have hl (m : ℕ) : (term m : ℝ) - 1/(2:ℝ)^m ∈ admitted := by
    have h := L _ (h64 m)
    rw [Nat.cast_mul, Nat.cast_pow] at h
    have he : (64:ℝ) / ((↑(64:ℕ) : ℝ) * (↑(2:ℕ) : ℝ)^m) = 1/(2:ℝ)^m := by
      norm_num
      field_simp
    rw [he] at h
    exact h
  have hc (m : ℕ) : sSup admitted ≤ (term m : ℝ) ∧
      (term m : ℝ) ≤ sSup admitted + 1/(2:ℝ)^m :=
    ⟨csSup_le hn (U _ (h64 m)), sub_le_iff_le_add.mp (le_csSup hb (hl m))⟩
  have heq : signedValue = sSup admitted := by
    rw [signedValue, (signed_differences _ hc).tsum_eq, add_sub_cancel]
  rw [heq]
  refine ⟨⟨?_, fun _ h => le_csSup hb h⟩, hc⟩
  have hg := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).const_div_atTop
    (1 : ℝ)
  have hlim := (signed_term_limit _ hc).sub hg
  rw [sub_zero] at hlim
  intro f hf hs M hM
  exact le_of_tendsto' (hlim.mul_const ((∫ x, f x) ^ 2)) fun m => hl m f hf hs M hM

theorem signed_hasSum
    (U : ∀ p : ℕ, 64 ≤ p → ∀ c ∈ admitted, c ≤ (approxQ p : ℝ))
    (L : ∀ p : ℕ, 64 ≤ p → (approxQ p : ℝ) - 64/(p : ℝ) ∈ admitted) :
    HasSum (fun m : ℕ => ((term (m+1) - term m : ℚ) : ℝ)) (signedValue - (term 0 : ℝ)) :=
  signed_differences signedValue (signed_series U L).2

theorem error_bound (m : ℕ) :
    signedValue ≤ (term m : ℝ) ∧ (term m : ℝ) ≤ signedValue + 1/(2:ℝ)^m :=
  (signed_series level_upper level_lower).2 m

theorem series_certificate :
    HasSum (fun m : ℕ => ((term (m+1) - term m : ℚ) : ℝ)) (signedValue - (term 0 : ℝ)) :=
  signed_hasSum level_upper level_lower

end OMA.S_signed_third_autocorrelation_constant

open OMA.S_signed_third_autocorrelation_constant

theorem OMA.solution : type_of% @OMA.S_signed_third_autocorrelation_constant.main := by
  exact (signed_series level_upper level_lower).1
