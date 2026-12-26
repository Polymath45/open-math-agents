import OMAReductions.R_oeis_a326410_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://oeis.org/A326410
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/reductions/oeis-a326410.R1.lean (@EN1AK)
/-!
At the end of each shell, the spiral has visited the full square of
radius r. We compute its four sides, prove coverage by induction, and
use the cardinality of the square to deduce uniqueness. Enlarging the
square by one then suffices for the neighbor bound once n ≥ 4.

The positive-index statement also includes the three smallest indices.
The given definition of pos places label 0 at the center. The last
lemma rules out that extra label for every n > 9.
-/
namespace Spiral326410
open Finset OMA.S_oeis_a326410

private def cut (j : ℕ) := (j+1)^2 / 4
private def last (r : ℕ) := 4*r^2 + 4*r + 1

private theorem last_succ (r : ℕ) : last (r+1) = last r + 8*r + 8 := by
  unfold last
  ring

private theorem last_pos (r : ℕ) : 1 ≤ last r := Nat.succ_pos _

private theorem cut_mono : Monotone cut := by
  intro i j h
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

private theorem direction {j k : ℕ} (lo : cut j < k) (hi : k ≤ cut (j+1)) :
    dir k = j % 4 := by
  have hj : j ≤ cut j := by
    unfold cut
    apply (Nat.le_div_iff_mul_le (by decide)).2
    cases j <;> nlinarith
  have e : ((range k).filter fun t => 1 ≤ t ∧ (t+1)^2 / 4 < k) = Icc 1 j := by
    ext t
    simp only [mem_filter, mem_range, mem_Icc]
    change t < k ∧ 1 ≤ t ∧ cut t < k ↔ _
    constructor
    · rintro ⟨_,ht,h⟩
      refine ⟨ht, ?_⟩
      by_contra! hgt
      exact (not_lt_of_ge (hi.trans (cut_mono hgt))) h
    · rintro ⟨ht,h⟩
      exact ⟨by omega, ht, (cut_mono h).trans_lt lo⟩
  rw [dir, e, Nat.card_Icc, Nat.add_sub_cancel]

private theorem walk {b : ℕ} {x y u v : ℤ} (hb : 1 ≤ b) (h : pos b = (x,y))
    (i : ℕ) (hd : ∀ t, b ≤ t → t < b+i → dirvec t = (u,v)) :
    pos (b+i) = (x + i*u, y + i*v) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have step : pos (b+i+1) =
        ((pos (b+i)).1 + (dirvec (b+i)).1, (pos (b+i)).2 + (dirvec (b+i)).2) := by
      unfold pos
      rw [sum_Ico_succ_top (by omega : 1 ≤ b+i), sum_Ico_succ_top (by omega : 1 ≤ b+i)]
    rw [Nat.add_succ, step, ih (fun t l r => hd t l (by omega)), hd (b+i) (by omega) (by omega)]
    simp only [Nat.cast_succ]
    congr 1 <;> ring

private theorem cuts (r : ℕ) :
    cut (4*r) = 4*r^2 + 2*r ∧ cut (4*r+1) = last r ∧
    cut (4*r+2) = last r + 2*r + 1 ∧ cut (4*r+3) = last r + 4*r + 3 ∧
    cut (4*r+4) = last r + 6*r + 5 ∧ cut (4*r+5) = last r + 8*r + 8 := by
  unfold cut last
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.div_eq_of_lt_le <;> nlinarith

private theorem legs {r : ℕ} (hr : pos (last r) = ((r:ℤ),-(r:ℤ))) :
    (∀ i : ℕ, i ≤ 2*r+1 → pos (last r+1+i) = ((r:ℤ)+1, (i:ℤ)-r)) ∧
    (∀ i : ℕ, i ≤ 2*r+2 → pos (last r+2*r+2+i) = (r+1-(i:ℤ), (r:ℤ)+1)) ∧
    (∀ i : ℕ, i ≤ 2*r+2 → pos (last r+4*r+4+i) = (-(r+1:ℤ), r+1-(i:ℤ))) ∧
    (∀ i : ℕ, i ≤ 2*r+2 → pos (last r+6*r+6+i) = ((i:ℤ)-(r+1), -(r+1:ℤ))) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := cuts r
  have hb := last_pos r
  have start : pos (last r+1) = ((r:ℤ)+1,-(r:ℤ)) := by
    have e := walk (u:=1) (v:=0) hb hr 1 (by
      intro t h ht
      have d := direction (j := 4*r) (k := t)
        (by rw [h₀]; unfold last at h; omega) (by rw [h₁]; omega)
      rw [dirvec,d,show 4*r%4=0 by omega]
      rfl)
    simpa using e
  have up (i : ℕ) (hi : i ≤ 2*r+1) : pos (last r+1+i) = ((r:ℤ)+1, (i:ℤ)-r) := by
    have e := walk (u:=0) (v:=1) (by omega) start i (by
      intro t h ht
      rw [dirvec, direction (j:=4*r+1) (k:=t) (by rw [h₁]; omega)
        (by rw [h₂]; omega),show (4*r+1)%4=1 by omega]
      rfl)
    rw [e]
    congr 1; ring
  have c₂ : pos (last r+2*r+2) = ((r:ℤ)+1,(r:ℤ)+1) := by
    rw [show last r+2*r+2 = last r+1+(2*r+1) by omega,up _ le_rfl]
    push_cast
    congr 1; ring
  have left (i : ℕ) (hi : i ≤ 2*r+2) : pos (last r+2*r+2+i) = (r+1-(i:ℤ),(r:ℤ)+1) := by
    have e := walk (u:=-1) (v:=0) (by omega) c₂ i (by
      intro t h ht
      rw [dirvec, direction (j:=4*r+2) (k:=t) (by rw [h₂]; omega)
        (by rw [h₃]; omega),show (4*r+2)%4=2 by omega]
      rfl)
    rw [e]
    congr 1; ring
  have c₃ : pos (last r+4*r+4) = (-(r+1:ℤ),(r:ℤ)+1) := by
    rw [show last r+4*r+4 = last r+2*r+2+(2*r+2) by omega,left _ le_rfl]
    push_cast
    congr 1; ring
  have down (i : ℕ) (hi : i ≤ 2*r+2) :
      pos (last r+4*r+4+i) = (-(r+1:ℤ),r+1-(i:ℤ)) := by
    have e := walk (u:=0) (v:=-1) (by omega) c₃ i (by
      intro t h ht
      rw [dirvec,direction (j:=4*r+3) (k:=t) (by rw [h₃]; omega)
        (by rw [h₄]; omega),show (4*r+3)%4=3 by omega]
      rfl)
    rw [e]
    congr 1; ring
  have c₄ : pos (last r+6*r+6) = (-(r+1:ℤ),-(r+1:ℤ)) := by
    rw [show last r+6*r+6 = last r+4*r+4+(2*r+2) by omega,down _ le_rfl]
    push_cast
    congr 1; ring
  refine ⟨up,left,down,?_⟩
  intro i hi
  have e := walk (u:=1) (v:=0) (by omega) c₄ i (by
    intro t h ht
    rw [dirvec,direction (j:=4*r+4) (k:=t) (by rw [h₄]; omega)
        (by rw [h₅]; omega),show (4*r+4)%4=0 by omega]
    rfl)
  rw [e]
  congr 1; ring

private theorem corner (r : ℕ) : pos (last r) = ((r:ℤ),-(r:ℤ)) := by
  induction r with
  | zero => simp [last, pos]
  | succ r ih =>
    rw [last_succ, show last r + 8*r + 8 = last r+6*r+6+(2*r+2) by omega,
      (legs ih).2.2.2 _ le_rfl]
    push_cast
    congr 1; ring


private theorem cover (r : ℕ) (x y : ℤ) (hx : |x| ≤ (r:ℤ)) (hy : |y| ≤ (r:ℤ)) :
    ∃ k ∈ Icc 1 (last r), pos k = (x,y) := by
  induction r with
  | zero =>
    have := abs_le.mp hx
    have := abs_le.mp hy
    have ex : x = 0 := by omega
    have ey : y = 0 := by omega
    exact ⟨1, by simp [last], by simp [pos, ex, ey]⟩
  | succ r ih =>
    obtain ⟨up,left,down,right⟩ := legs (corner r)
    have xb := abs_le.mp hx
    have yb := abs_le.mp hy
    have endpt := last_succ r
    have base := last_pos r
    by_cases ht : y = (r:ℤ)+1
    · let i := ((r:ℤ)+1-x).toNat
      refine ⟨last r+2*r+2+i, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [left i (by omega)]
      congr 1 <;> omega
    by_cases hb : y = -((r:ℤ)+1)
    · let i := (x+((r:ℤ)+1)).toNat
      refine ⟨last r+6*r+6+i, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [right i (by omega)]
      congr 1 <;> omega
    by_cases hl : x = -((r:ℤ)+1)
    · let i := ((r:ℤ)+1-y).toNat
      refine ⟨last r+4*r+4+i, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [down i (by omega)]
      congr 1 <;> omega
    by_cases hr : x = (r:ℤ)+1
    · let i := (y+r).toNat
      refine ⟨last r+1+i, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [up i (by omega)]
      congr 1 <;> omega
    obtain ⟨k,hk,he⟩ := ih (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
    rw [mem_Icc] at hk
    exact ⟨k,mem_Icc.mpr ⟨hk.1,by omega⟩,he⟩

private noncomputable def square (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r:ℤ)) r ×ˢ Icc (-(r:ℤ)) r

private theorem size (r : ℕ) : (square r).card = (Icc 1 (last r)).card := by
  rw [square, card_product, Int.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
    show ((r:ℤ)+1 - -r).toNat = 2*r+1 by omega]
  unfold last
  ring

private theorem filled_square (r : ℕ) : (Icc 1 (last r)).image pos = square r := by
  symm
  apply eq_of_subset_of_card_le _ (card_image_le.trans (size r).ge)
  rintro ⟨x,y⟩ h
  rw [square,mem_product,mem_Icc,mem_Icc] at h
  exact mem_image.mpr (cover r x y (abs_le.mpr h.1) (abs_le.mpr h.2))

private theorem within {n r : ℕ} (lo : 1 ≤ n) (hi : n ≤ last r) :
    |(pos n).1| ≤ (r:ℤ) ∧ |(pos n).2| ≤ (r:ℤ) := by
  have h : pos n ∈ square r := by
    rw [← filled_square]
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨lo,hi⟩)
  simpa only [square, mem_product, mem_Icc, abs_le] using h

theorem unique {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : pos i = pos j) : i = j := by
  let r := i+j
  have h : Set.InjOn pos (Icc 1 (last r) : Finset ℕ) :=
    card_image_iff.mp (by rw [filled_square, size])
  have hr : r ≤ last r := by unfold last; omega
  exact h (mem_Icc.mpr ⟨hi,by omega⟩) (mem_Icc.mpr ⟨hj,by omega⟩) he


private theorem expand_limit {n : ℕ} (hn : 4 ≤ n) :
    ∃ r, n ≤ last r ∧ last (r+1) < 4*n+10 := by
  have h : ∃ r, n ≤ last r := ⟨n, by unfold last; omega⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases e : Nat.find h with
  | zero => unfold last; omega
  | succ t =>
    have low : ¬ n ≤ last t := Nat.find_min h (by omega)
    cases t with
    | zero => unfold last; omega
    | succ u =>
      unfold last at low ⊢
      nlinarith

private theorem small_strip {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ 2) (hy : -1 ≤ y ∧ y ≤ 2) :
    ∃ m, 1 ≤ m ∧ m ≤ 15 ∧ pos m = (x,y) := by
  by_cases h : x = 2
  · let i := (y+1).toNat
    refine ⟨last 1 + 1 + i, by unfold last; omega, by unfold last; omega, ?_⟩
    rw [(legs (corner 1)).1 i (by omega)]
    congr 1 <;> omega
  by_cases t : y = 2
  · let i := (2-x).toNat
    refine ⟨last 1 + 2*1 + 2 + i, by unfold last; omega, by unfold last; omega, ?_⟩
    rw [(legs (corner 1)).2.1 i (by omega)]
    congr 1 <;> omega
  obtain ⟨m,hm,he⟩ := cover 1 x y (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  rw [mem_Icc, last] at hm
  exact ⟨m,hm.1,by omega,he⟩

private theorem nearby {n : ℕ} {p : ℤ × ℤ} (hn : 1 ≤ n)
    (hx : |p.1-(pos n).1| ≤ 1) (hy : |p.2-(pos n).2| ≤ 1) :
    ∃ m, 1 ≤ m ∧ m < 4*n+10 ∧ pos m = p := by
  rw [abs_le] at hx hy
  by_cases h : n = 2 ∨ n = 3
  · have hp : pos n = (1,0) ∨ pos n = (1,1) := by
      rcases h with rfl | rfl
      · left
        simpa [last] using (legs (corner 0)).1 0 (by decide)
      · right
        simpa [last] using (legs (corner 0)).1 1 (by decide)
    obtain ⟨m,hm,hu,he⟩ := small_strip (x:=p.1) (y:=p.2)
      (by rcases hp with e|e <;> rw [e] at hx <;> omega)
      (by rcases hp with e|e <;> rw [e] at hy <;> omega)
    exact ⟨m,hm,by omega,he⟩
  obtain ⟨r,hr,hb⟩ : ∃ r, n ≤ last r ∧ last (r+1) < 4*n+10 := by
    by_cases e : n = 1
    · exact ⟨0,by unfold last; omega,by unfold last; omega⟩
    exact expand_limit (by omega)
  obtain ⟨h₁,h₂⟩ := within hn hr
  rw [abs_le] at h₁ h₂
  obtain ⟨m,hm,he⟩ := cover (r+1) p.1 p.2 (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  rw [mem_Icc] at hm
  exact ⟨m,hm.1,by omega,he⟩

private noncomputable def ring8 (p : ℤ × ℤ) :=
  ((Icc (p.1-1) (p.1+1)) ×ˢ (Icc (p.2-1) (p.2+1))).erase p

private theorem ring_mem (p q : ℤ × ℤ) :
    q ∈ ring8 p ↔ q ≠ p ∧ |q.1-p.1| ≤ 1 ∧ |q.2-p.2| ≤ 1 := by
  simp only [ring8, mem_erase, mem_product, mem_Icc, abs_le]
  apply and_congr_right
  intro _
  omega

private theorem ring_card (p : ℤ × ℤ) : (ring8 p).card = 8 := by
  unfold ring8
  rw [card_erase_of_mem (by simp only [mem_product,mem_Icc]; omega), card_product,
    Int.card_Icc, Int.card_Icc,
    show (p.1+1+1-(p.1-1)).toNat = 3 by omega,
    show (p.2+1+1-(p.2-1)).toNat = 3 by omega]

/-- For any positive label, all eight adjacent positive labels occur before the cutoff. -/
theorem positive_neighbors (n : ℕ) (hn : 1 ≤ n) :
    ∃ v : Fin 8 → ℕ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧ (∀ i, v i < 4*n+10) ∧
      ∀ m : ℕ, 1 ≤ m → (adj m n ↔ ∃ i, v i = m) := by
  let e := (Finset.equivFinOfCardEq (ring_card (pos n))).symm
  have h (i : Fin 8) := (ring_mem (pos n) (e i).val).mp (e i).property
  choose v hv hu he using fun i => nearby (p:=(e i).val) hn (h i).2.1 (h i).2.2
  refine ⟨v,?_,hv,hu,?_⟩
  · intro i j hij
    apply e.injective
    exact Subtype.ext ((he i).symm.trans ((congrArg pos hij).trans (he j)))
  · intro m hm
    constructor
    · rintro ⟨hne,hx,hy⟩
      have hm' : pos m ∈ ring8 (pos n) :=
        (ring_mem ..).mpr ⟨fun he => hne (unique hm hn he), hx, hy⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨pos m,hm'⟩
      exact ⟨i, unique (hv i) hm ((he i).trans (congrArg Subtype.val hi))⟩
    · rintro ⟨i,rfl⟩
      have t := h i
      rw [← he i] at t
      exact ⟨fun hi => t.1 (congrArg pos hi),t.2⟩

theorem no_zero {n : ℕ} (hn : 9 < n) : ¬ adj 0 n := by
  rintro ⟨_,hx,hy⟩
  have h0 : pos 0 = (0,0) := by simp [pos]
  simp only [h0,abs_le] at hx hy
  obtain ⟨m,hm,he⟩ := cover 1 (pos n).1 (pos n).2
    (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  rw [mem_Icc,last] at hm
  have := unique hm.1 (show 1 ≤ n by omega) (show pos m = pos n from he)
  omega

end Spiral326410

theorem OMA.solution : OMA.R_oeis_a326410_R1_H1_R1.H2 := by
  intro n hn
  obtain ⟨v,hi,hp,hu,hv⟩ := Spiral326410.positive_neighbors n (by omega)
  refine ⟨v,hi,hp,hu,?_⟩
  intro m
  by_cases h : 1 ≤ m
  · exact hv m h
  · have hm : m = 0 := by omega
    subst m
    exact iff_of_false (Spiral326410.no_zero (by omega))
      (by rintro ⟨i,he⟩; have := hp i; omega)

