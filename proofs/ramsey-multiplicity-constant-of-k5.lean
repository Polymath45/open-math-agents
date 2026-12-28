import OMAStatements.S_ramsey_multiplicity_constant_of_k5

open Finset Filter Topology
noncomputable section
namespace OMA.S_ramsey_multiplicity_constant_of_k5

def Mono {n : ℕ} (c : Paint n) (f : Fin 5 → Fin n) : Prop :=
  ∀ i j : Fin 5, i ≠ j → c s(f i, f j) = c s(f 0, f 1)

instance {n : ℕ} (c : Paint n) (f : Fin 5 → Fin n) : Decidable (Mono c f) := by
  unfold Mono
  infer_instance

def hits {n : ℕ} (c : Paint n) : ℕ :=
  (univ.filter (fun f : Lab n => Mono c f)).card

def leastHits (n : ℕ) : ℕ :=
  univ.inf' (by exact ⟨fun _ => false, mem_univ _⟩ : (univ : Finset (Paint n)).Nonempty) hits

noncomputable def density (n : ℕ) : ℝ := (leastHits n : ℝ) / total n

/- The 120 labellings of a five-set give the same event. -/
theorem plain_iff {n : ℕ} (c : Paint n) (f : Lab n) :
    PlainMono c (univ.map f) ↔ Mono c f := by
  constructor
  · rintro ⟨b, hb⟩ i j hij
    have hf (k : Fin 5) : f k ∈ univ.map f := mem_map.mpr ⟨k, mem_univ _, rfl⟩
    exact (hb _ (hf i) _ (hf j) (f.injective.ne hij)).trans
      (hb _ (hf 0) _ (hf 1) (f.injective.ne (by decide))).symm
  · intro h
    refine ⟨c s(f 0, f 1), ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    exact h i j (fun hij => hxy (congrArg f hij))

theorem plain_fiber {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 5) :
    (univ.filter (fun f : Lab n => univ.map f = S)).card = 120 := by
  let v : S ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let E : {f : Lab n // univ.map f = S} ≃ (Fin 5 ↪ S) :=
    { toFun := fun f =>
        ⟨fun i => ⟨f.val i, (congrArg (fun t => f.val i ∈ t) f.property).mp
          (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩,
          fun _ _ h => f.val.injective (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨g.trans v, by
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := mem_map.mp hx
          exact (g i).property
        · rw [card_map, card_univ, Fintype.card_fin, hS]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin, hS]
  decide

theorem plain_count {n : ℕ} (c : Paint n) : hits c = 120 * plainHits c := by
  let L := univ.filter (fun f : Lab n => Mono c f)
  let U := (univ.powersetCard 5).filter (PlainMono c)
  have hmap : (L : Set (Lab n)).MapsTo (fun f : Lab n => univ.map f) U := by
    intro f hf
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp⟩,
      (plain_iff c f).mpr (mem_filter.mp hf).2⟩
  have hcard (S : Finset (Fin n)) (hS : S ∈ U) :
      (L.filter (fun f => univ.map f = S)).card = 120 := by
    obtain ⟨hS', hm⟩ := mem_filter.mp hS
    rw [← plain_fiber (mem_powersetCard.mp hS').2]
    congr 1
    ext f
    simp only [L, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun he => (plain_iff c f).mp (he.symm ▸ hm)
  change L.card = 120 * U.card
  rw [card_eq_sum_card_fiberwise hmap, sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]

theorem plain_min_count (n : ℕ) : leastHits n = 120 * plainMin n := by
  have hmono : Monotone (fun m : ℕ => 120 * m) := fun _ _ h => Nat.mul_le_mul_left _ h
  have heq : (hits (n := n)) = (fun m : ℕ => 120 * m) ∘ plainHits := funext plain_count
  unfold leastHits plainMin
  rw [heq]
  exact (apply_inf'_eq_inf'_comp _ (fun m : ℕ => 120 * m) (fun _ _ => hmono.map_min)).symm

theorem plain_eq (n : ℕ) : plainDensity n = density n := by
  have heq : total n = 120 * n.choose 5 := by
    rw [total, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    rfl
  rw [plainDensity, density, plain_min_count, heq, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by norm_num)]

theorem edgeLink_constant {n : ℕ} {F : Finset (Lab n)} {c : Paint n}
    (h : ∀ f ∈ F, Mono c f) (e e' : Edge n) (he : Relation.EqvGen (edgeLink F) e e') :
    c e = c e' := by
  induction he with
  | rel x y hxy =>
    obtain ⟨f, hf, i, j, hij, rfl, rfl⟩ := hxy
    exact h f hf i j hij
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ hxy hyz => exact hxy.trans hyz

/- Choose one bit independently on each forced equivalence class. -/
theorem component_count {n : ℕ} (F : Finset (Lab n)) :
    (univ.filter (fun c : Paint n => ∀ f ∈ F, Mono c f)).card = 2 ^ components F := by
  let S := Relation.EqvGen.setoid (edgeLink F)
  let E : {c : Paint n // ∀ f ∈ F, Mono c f} ≃ (Quotient S → Bool) :=
    { toFun := fun c => Quotient.lift c.val (edgeLink_constant c.property)
      invFun := fun b => ⟨fun e => b (Quotient.mk S e), by
        intro f hf i j hij
        exact congrArg b (Quotient.sound (s := S)
          (Relation.EqvGen.rel _ _ ⟨f, hf, i, j, hij, rfl, rfl⟩))⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro b
        funext q
        induction q using Quotient.inductionOn with
        | _ e => rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr E, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rfl

/- Each nonmonochromatic tuple has weight two and each monochromatic tuple has weight one. -/
theorem weight_expansion {n : ℕ} (c : Paint n) :
    (2 : ℤ)^(total n - hits c) =
      ∑ F ∈ (univ : Finset (Lab n)).powerset,
        ((-1 : ℤ)^F.card * 2^(total n - F.card)) *
        (if ∀ f ∈ F, Mono c f then 1 else 0) := by
  let u (f : Lab n) : ℤ := -1 * (if Mono c f then 1 else 0)
  have hc : (∏ f : Lab n, (u f + 2)) = 2^(total n - hits c) := by
    have hf (f : Lab n) : (u f + 2) = if Mono c f then 1 else 2 := by
      unfold u
      split <;> norm_num
    simp_rw [hf]
    rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not,
      card_sdiff_of_subset (filter_subset _ _), card_univ]
    rfl
  rw [←hc, prod_add u (fun _ => (2:ℤ))]
  refine sum_congr rfl (fun F _ => ?_)
  dsimp only [u]
  rw [prod_mul_distrib, prod_const, prod_const, prod_boole,
    card_sdiff_of_subset (subset_univ F), card_univ]
  unfold total
  rw [mul_right_comm]
  by_cases hw : ∀ f ∈ F, Mono c f <;> simp [hw]

theorem partition_eq (n : ℕ) (r : Finset (Lab n) → ℕ)
    (hr : ∀ F : Finset (Lab n),
      (univ.filter (fun c : Paint n => ∀ f ∈ F, Mono c f)).card = 2 ^ r F) :
    partition n r = ∑ c : Paint n, (2 : ℤ) ^ (total n - hits c) := by
  simp_rw [weight_expansion]
  rw [sum_comm]
  unfold partition
  refine sum_congr rfl (fun F _ => ?_)
  rw [← mul_sum, sum_boole, hr, pow_add, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

/- The largest weight controls the log of the sum up to the bit count of the colouring. -/
theorem pressure_total_lower (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ total n := by
  have ht : total n = n.descFactorial 5 := by
    unfold total Lab
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [ht]
  let m := n + 1 - 5
  have hnm : n ≤ 2*m := by dsimp [m]; omega
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hm2 : 8 ≤ m^2 := by
    exact le_trans (show 8 ≤ 3^2 by decide) (Nat.pow_le_pow_left hm 2)
  calc
    n^3 ≤ (2*m)^3 := Nat.pow_le_pow_left hnm _
    _ = 8*m^3 := by ring
    _ ≤ m^2*m^3 := Nat.mul_le_mul_right _ hm2
    _ = m^5 := by ring
    _ ≤ n.descFactorial 5 := Nat.pow_sub_le_descFactorial n 5

theorem pressure_paint_card (n : ℕ) : Fintype.card (Paint n) ≤ 2^(n^2) := by
  unfold Paint Edge
  rw [Fintype.card_fun, Fintype.card_bool]
  apply Nat.pow_le_pow_right (by decide)
  have h := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin n))
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using h

theorem pressure_log_bounds (n : ℕ) (Z : ℤ)
    (hz : Z = ∑ c : Paint n, (2:ℤ) ^ (total n - hits c)) :
    total n ≤ Nat.log 2 Z.toNat + leastHits n ∧
    Nat.log 2 Z.toNat + leastHits n ≤ n^2 + total n := by
  have hz' : Z.toNat = ∑ c : Paint n, (2:ℕ) ^ (total n - hits c) := by
    have h : Z = ((∑ c : Paint n, (2:ℕ) ^ (total n - hits c) : ℕ):ℤ) := by
      push_cast
      exact hz
    rw [h, Int.toNat_natCast]
  have hp : (univ : Finset (Paint n)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  obtain ⟨c₀, hc, heq⟩ := Finset.exists_mem_eq_inf' hp hits
  change leastHits n = hits c₀ at heq
  have hle : leastHits n ≤ total n := by
    rw [heq]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  have hlo : 2^(total n - leastHits n) ≤ Z.toNat := by
    rw [hz', heq]
    exact Finset.single_le_sum (f := fun c : Paint n => (2:ℕ) ^ (total n - hits c))
      (fun _ _ => Nat.zero_le _) hc
  have hhi : Z.toNat ≤ 2^(n^2 + (total n - leastHits n)) := by
    rw [hz', pow_add]
    calc
      _ ≤ ∑ _ : Paint n, 2 ^ (total n - leastHits n) := by
        refine Finset.sum_le_sum fun c h => ?_
        have hleast : leastHits n ≤ hits c := Finset.inf'_le hits h
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hleast _)
      _ = Fintype.card (Paint n) * 2 ^ (total n - leastHits n) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (pressure_paint_card n)
  have hl := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hlo
  have hu := Nat.log_mono_right (b := 2) hhi
  rw [Nat.log_pow (by decide)] at hu
  omega

theorem pressure_estimate (n : ℕ) (hn : 10 ≤ n) (Z : ℤ)
    (hz : Z = ∑ c : Paint n, (2:ℤ) ^ (total n - hits c)) :
    |(1 - ((Nat.log 2 Z.toNat : ℕ):ℝ) / (total n : ℝ)) - density n| ≤ 1 / (n:ℝ) := by
  obtain ⟨hl, hu⟩ := pressure_log_bounds n Z hz
  have hl' : (total n : ℝ) ≤ (Nat.log 2 Z.toNat : ℝ) + leastHits n := by exact_mod_cast hl
  have hu' : (Nat.log 2 Z.toNat : ℝ) + leastHits n ≤ (n:ℝ)^2 + total n := by exact_mod_cast hu
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (n:ℝ)^3 ≤ (total n : ℝ) := by exact_mod_cast pressure_total_lower n hn
  have ht' : (0:ℝ) < total n := (pow_pos hn' 3).trans_le ht
  have he : (1 - (Nat.log 2 Z.toNat : ℝ) / total n) - density n =
      -(((Nat.log 2 Z.toNat : ℝ) + leastHits n - total n) / total n) := by
    unfold density
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl') ht'.le)]
  apply le_trans (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hu') ht'.le)
  rw [div_le_div_iff₀ ht' hn', one_mul, ← pow_succ]
  exact ht

/- A uniform vertex map restricts to a uniform map on each labelled five-set. -/
theorem ks_average {m n : ℕ} (e : Lab m) (w : (Fin 5 → Fin n) → ℕ) :
    n^5 * (∑ g : Fin m → Fin n, w (g ∘ e)) = n^m * (∑ u, w u) := by
  classical
  let replace := fun (g : Fin m → Fin n) (u : Fin 5 → Fin n) (j : Fin m) =>
    if h : ∃ i, e i = j then u h.choose else g j
  have insert (g : Fin m → Fin n) (u : Fin 5 → Fin n) (i : Fin 5) :
      replace g u (e i) = u i := by
    have hi : ∃ k, e k = e i := ⟨i, rfl⟩
    unfold replace
    rw [dif_pos hi, e.injective hi.choose_spec]
  let swap := fun r : (Fin m → Fin n) × (Fin 5 → Fin n) =>
    (replace r.1 r.2, r.1 ∘ e)
  have inv : Function.Involutive swap := by
    rintro ⟨g,u⟩
    apply Prod.ext
    · funext j
      change replace (replace g u) (g ∘ e) j = g j
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        rw [insert]
        rfl
      · simp only [replace, dif_neg h]
    · funext i
      exact insert g u i
  let T : ((Fin m → Fin n) × (Fin 5 → Fin n)) ≃ ((Fin m → Fin n) × (Fin 5 → Fin n)) :=
    ⟨swap, swap, inv, inv⟩
  have he := Fintype.sum_equiv T (fun r => w (r.1 ∘ e)) (fun r => w r.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type (fun r => w r.2)] at he
  simpa only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] using he

def ks_allHits {n : ℕ} (c : Paint n) : ℕ :=
  (univ.filter (fun f : Fin 5 → Fin n => Mono c f)).card

theorem ks_complement {n : ℕ} (c : Paint n) :
    ks_allHits c + total n ≤ hits c + n^5 := by
  have hk : (univ.filter (fun e : Lab n => ¬ Mono c e)).card ≤
      (univ.filter (fun f : Fin 5 → Fin n => ¬ Mono c f)).card := by
    refine card_le_card_of_injOn (fun e : Lab n => (e : Fin 5 → Fin n)) ?_ ?_
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    · exact fun e _ e' _ he => Function.Embedding.coe_injective he
  have h₁ := card_filter_add_card_filter_not (s := univ) (fun e : Lab n => Mono c e)
  have h₂ := card_filter_add_card_filter_not (s := univ) (fun f : Fin 5 → Fin n => Mono c f)
  rw [card_univ] at h₁
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h₂
  unfold total hits ks_allHits
  omega

theorem ks_transfer {m n : ℕ} (hn : 5 ≤ n) (c : Paint n) :
    n^5 * leastHits m ≤ total m * ks_allHits c := by
  let w := fun u : Fin 5 → Fin n => if Mono c u then (1:ℕ) else 0
  let color := fun g : Fin m → Fin n => fun p : Edge m => c (Sym2.map g p)
  have hleast (g : Fin m → Fin n) : leastHits m ≤ ∑ e : Lab m, w (g ∘ e) := by
    have h : leastHits m ≤ hits (color g) := inf'_le hits (mem_univ _)
    unfold hits at h
    rw [card_filter] at h
    refine h.trans_eq (sum_congr rfl ?_)
    intro e _
    have hm : Mono (color g) e ↔ Mono c (g ∘ e) := by
      simp only [color, Mono, Sym2.map_mk, Function.comp_apply]
    simp only [w, hm]
  have hmass : (∑ u, w u) = ks_allHits c := (card_filter _ _).symm
  have hnm : 0 < n^m := pow_pos (by omega : 0 < n) _
  apply Nat.le_of_mul_le_mul_left _ hnm
  calc
    n^m * (n^5 * leastHits m) = n^5 * (∑ _g : Fin m → Fin n, leastHits m) := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      ring
    _ ≤ n^5 * (∑ g : Fin m → Fin n, ∑ e : Lab m, w (g ∘ e)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun g _ => hleast g)
    _ = ∑ e : Lab m, n^5 * ∑ g : Fin m → Fin n, w (g ∘ e) := by
      rw [sum_comm, mul_sum]
    _ = n^m * (total m * ks_allHits c) := by
      simp_rw [ks_average, hmass]
      rw [sum_const, card_univ, smul_eq_mul]
      unfold total
      ring

theorem ks_total (n : ℕ) : total n = n.descFactorial 5 := by
  simp only [total, Lab, Fintype.card_embedding_eq, Fintype.card_fin]

theorem ks_collisions (n : ℕ) (hn : 5 ≤ n) :
    (n:ℝ)^5 ≤ (total n:ℝ) + 10 * (n:ℝ)^4 := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [ks_total]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n), Nat.sub_zero,
    Nat.cast_one, Nat.cast_ofNat]
  have h1 : (0:ℝ) ≤ (n:ℝ)^2 * (35 * n - 50) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : (0:ℝ) ≤ 24 * n := by positivity
  linarith only [h1, h2]

theorem sampling (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    density m ≤ density n + 10 / (n:ℝ) := by
  have hpaint : (univ : Finset (Paint n)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' hpaint hits
  change leastHits n = hits c at hc
  have htm : (0:ℝ) < total m := by
    exact_mod_cast (show 0 < total m by rw [ks_total]; exact Nat.descFactorial_pos.mpr hm)
  have htn : (0:ℝ) < total n := by
    exact_mod_cast (show 0 < total n by rw [ks_total]; exact Nat.descFactorial_pos.mpr hn)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₅ : (total n:ℝ) ≤ (n:ℝ)^5 := by
    rw [ks_total]
    exact_mod_cast Nat.descFactorial_le_pow n 5
  have htr : (n:ℝ)^5 * (leastHits m : ℝ) ≤ (total m : ℝ) * (ks_allHits c : ℝ) := by
    exact_mod_cast ks_transfer (m := m) hn c
  have hcom : (ks_allHits c : ℝ) + (total n:ℝ) ≤ (hits c:ℝ) + (n:ℝ)^5 := by
    exact_mod_cast ks_complement c
  have hcol : (ks_allHits c : ℝ) ≤ (hits c:ℝ) + 10*(n:ℝ)^4 := by
    linarith only [hcom, ks_collisions n hn]
  unfold density
  rw [hc]
  calc
    (leastHits m : ℝ) / total m ≤ (ks_allHits c : ℝ) / (n:ℝ)^5 := by
      apply (div_le_div_iff₀ htm (by positivity)).mpr
      rwa [mul_comm, mul_comm (ks_allHits c : ℝ)]
    _ ≤ ((hits c:ℝ) + 10 * (n:ℝ)^4) / (n:ℝ)^5 :=
      div_le_div_of_nonneg_right hcol (by positivity)
    _ = (hits c:ℝ) / (n:ℝ)^5 + 10 / (n:ℝ) := by
      rw [add_div]
      congr 1
      field_simp
    _ ≤ (hits c:ℝ) / total n + 10 / (n:ℝ) :=
      add_le_add_left (div_le_div_of_nonneg_left (by positivity) htn hn₅) _

theorem sampling_limit
    (hs : ∀ m n : ℕ, 5 ≤ m → 5 ≤ n → density m ≤ density n + 10 / (n:ℝ)) :
    ∃ C : ℝ, Tendsto density atTop (𝓝 C) ∧
      ∀ n : ℕ, 5 ≤ n → density n ≤ C ∧ C ≤ density n + 10 / (n:ℝ) := by
  let S := density '' Set.Ici 5
  have non : S.Nonempty := ⟨density 5, 5, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hb (n : ℕ) (hn : 5 ≤ n) : density n + 10/(n:ℝ) ∈ upperBounds S := by
    rintro _ ⟨m, hm, rfl⟩
    exact hs m n hm hn
  have bdd : BddAbove S := ⟨_, hb 5 le_rfl⟩
  have near (n : ℕ) (hn : 5 ≤ n) :
      density n ≤ sSup S ∧ sSup S ≤ density n + 10 / (n:ℝ) :=
    ⟨le_csSup bdd ⟨n, hn, rfl⟩, csSup_le non (hb n hn)⟩
  refine ⟨sSup S, ?_, near⟩
  have hl : Tendsto (fun n : ℕ => sSup S - 10 / (n:ℝ)) atTop (𝓝 (sSup S)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := sSup S)).sub (tendsto_natCast_atTop_atTop.const_div_atTop (10:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_ge_atTop 5).mono (fun n hn => by linarith [(near n hn).2]))
    ((eventually_ge_atTop 5).mono (fun n hn => (near n hn).1))


/- Geometric error estimate and absolute convergence of the difference series. -/
theorem rank_estimate (C : ℝ)
    (hC : ∀ n : ℕ, 5 ≤ n → density n ≤ C ∧ C ≤ density n + 10 / (n:ℝ))
    (he : ∀ n : ℕ, 10 ≤ n →
      |(1 - (Nat.log 2 (partition n components).toNat : ℝ) / (total n : ℝ)) - density n| ≤
        1 / (n:ℝ)) (m : ℕ) :
    (term m : ℝ) ≤ C ∧ C ≤ (term m : ℝ) + 1/(2:ℝ)^m := by
  let n := 12 * 2 ^ m
  have hn : 12 ≤ n := by
    simpa only [n, mul_one] using Nat.mul_le_mul_left 12 (Nat.one_le_two_pow (n := m))
  have h := hC n (by omega)
  obtain ⟨hl, hu⟩ := abs_le.mp (he n (by omega))
  have hid : 1/(2:ℝ)^m = 12 / (n:ℝ) := by unfold n; push_cast; field_simp
  change (approx n : ℝ) ≤ C ∧ C ≤ (approx n : ℝ) + 1/(2:ℝ)^m
  rw [hid]
  unfold approx
  push_cast
  obtain ⟨h1,h2⟩ := h
  simp only [div_eq_mul_inv] at hl hu h2 ⊢
  constructor <;> linarith

theorem rank_term_limit (c : ℝ)
    (hc : ∀ m : ℕ, (term m : ℝ) ≤ c ∧ c ≤ (term m : ℝ) + 1/(2:ℝ)^m) :
    Filter.Tendsto (fun m => (term m : ℝ)) Filter.atTop (nhds c) := by
  have hg := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).const_div_atTop
    (1 : ℝ)
  have hu : Filter.Tendsto (fun m : ℕ => c - 1/(2:ℝ)^m) Filter.atTop (nhds c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds
    (fun m => by dsimp; linarith [(hc m).2]) (fun m => (hc m).1)

theorem rank_differences (c : ℝ)
    (hc : ∀ m : ℕ, (term m : ℝ) ≤ c ∧ c ≤ (term m : ℝ) + 1/(2:ℝ)^m) :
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
  exact (rank_term_limit c hc).sub_const _

theorem component_formula :
    Tendsto density atTop (𝓝 value) ∧
      (∀ m : ℕ, (term m : ℝ) ≤ value ∧ value ≤ (term m : ℝ) + 1/(2:ℝ)^m) ∧
      HasSum (fun m : ℕ => ((term (m+1) - term m : ℚ) : ℝ)) (value - (term 0 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := sampling_limit sampling
  have he := rank_estimate C h (fun n hn =>
    pressure_estimate n hn _ (partition_eq n components component_count))
  have hsum := rank_differences C he
  have hv : value = C := by rw [value, hsum.tsum_eq, add_sub_cancel]
  rw [hv]
  exact ⟨hC, he, hsum⟩

end OMA.S_ramsey_multiplicity_constant_of_k5

end

open OMA.S_ramsey_multiplicity_constant_of_k5 Filter Topology

theorem OMA.solution : type_of% @OMA.S_ramsey_multiplicity_constant_of_k5.main := by
  have h : plainDensity = density := funext plain_eq
  rw [h]
  exact component_formula.1
