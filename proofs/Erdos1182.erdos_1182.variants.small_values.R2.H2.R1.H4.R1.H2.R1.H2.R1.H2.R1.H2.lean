import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Polymath45
-- H2 := ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23),   let T (S : Finset (Fin 23)) := univ\S   let B (S : Finset (Fin 23)) := (T S).filter (fun a=>2≤((T S).filter (C.Adj a)).card)   let d (S : Finset (Fin 23)) (x : Fin 23) := (S.filter (C.Adj x)).card   let j (S : Finset (Fin 23)) (x y : Fin 23) := (S.filter (fun u=>C.Adj x u∧C.Adj y u)).card   let I (S : Finset (Fin 23)) := S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23))   C.CliqueFree 3 →   (∀ S : Finset (Fin 23), C.IsIndepSet (S:Set (Fin 23))→S.card≤10) →   (∃ S:Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S:Set (Fin 23)) ∧ ∀ x y, x∉S→y∉S→x≠y→     ¬((d S x≤3∧d S y≤4)∨(d S y≤3∧d S x≤4)∨(¬C.Adj x y∧       ((min (d S x) (d S y)=j S x y∧max (d S x) (d S y)≤5)∨        (d S x=4∧d S y=4∧3≤j S x y))))) →   (∀ S:Finset (Fin 23), S.card=10→C.IsIndepSet (S:Set (Fin 23))→7≤(B S).card) →     (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ


/-!
Call an exterior vertex a branch vertex if it has at least two exterior
neighbors. Seven of the thirteen exterior vertices are branch vertices.
If no branch vertex had two neighbors among the others, each would need
a distinct neighbor among the remaining six vertices.

The support of a vertex is its set of neighbors in the independent
ten-set. The forbidden pairs force each branch support to have size
four. Along the resulting three-vertex path the middle support is
disjoint from both end supports, whose intersection has size two.
Order the ten labels by the four regions of sizes 4, 2, 2, 2, then
append the three path vertices. For each target the twelve five-bit
digits of its placement are checked against this upper bound on edges.
-/
open Finset SimpleGraph
open scoped Classical

namespace ExteriorPath

abbrev V := Fin 23

noncomputable def A (C : SimpleGraph V) (S : Finset V) (x : V) := S.filter (C.Adj x)
def T (S : Finset V) := univ \ S
noncomputable def B (C : SimpleGraph V) (S : Finset V) :=
  (T S).filter (fun x => 2 ≤ ((T S).filter (C.Adj x)).card)

def Clean (C : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y, x ∉ S → y ∉ S → x ≠ y →
    ¬ (((A C S x).card ≤ 3 ∧ (A C S y).card ≤ 4) ∨
        ((A C S y).card ≤ 3 ∧ (A C S x).card ≤ 4) ∨
        (¬ C.Adj x y ∧
          ((min (A C S x).card (A C S y).card = (A C S x ∩ A C S y).card ∧
              max (A C S x).card (A C S y).card ≤ 5) ∨
            ((A C S x).card = 4 ∧ (A C S y).card = 4 ∧ 3 ≤ (A C S x ∩ A C S y).card))))

variable {C : SimpleGraph V} {S : Finset V} {x y z : V}

theorem tri (ht : C.CliqueFree 3) (hx : C.Adj x y) (hz : C.Adj x z) : ¬ C.Adj y z :=
  fun e => ht _ (is3Clique_triple_iff.mpr ⟨hx,hz,e⟩)

theorem outside (hx : x ∈ B C S) : x ∉ S :=
  (mem_sdiff.mp (mem_filter.mp hx).1).2

theorem two (hx : x ∈ B C S) :
    ∃ y z, y ∈ T S ∧ z ∈ T S ∧ y ≠ z ∧ C.Adj x y ∧ C.Adj x z := by
  have hc : 1 < ((T S).filter (C.Adj x)).card := (mem_filter.mp hx).2
  obtain ⟨y,hy,z,hz,h⟩ := one_lt_card.mp hc
  exact ⟨y,z,(mem_filter.mp hy).1,(mem_filter.mp hz).1,h,(mem_filter.mp hy).2,(mem_filter.mp hz).2⟩

theorem uniqueNbr (hx : x ∈ T S \ B C S) (hy : y ∈ B C S) (hz : z ∈ B C S)
    (e : C.Adj x y) (f : C.Adj x z) : y = z := by
  by_contra h
  have h₂ : 1 < ((T S).filter (C.Adj x)).card :=
    one_lt_card.mpr ⟨y,mem_filter.mpr ⟨(mem_filter.mp hy).1,e⟩,
      z,mem_filter.mpr ⟨(mem_filter.mp hz).1,f⟩,h⟩
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h₂⟩)

def Path (C : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ x y z, x ∈ B C S ∧ y ∈ B C S ∧ z ∈ B C S ∧ y ≠ z ∧ C.Adj x y ∧ C.Adj x z

theorem path_of_seven (hS : S.card = 10) (hB : 7 ≤ (B C S).card) : Path C S := by
  by_contra hn
  have pick (x : ↥(B C S)) : ∃ y : ↥(T S \ B C S), C.Adj x.val y.val := by
    obtain ⟨y,z,hy,hz,hyz,e,f⟩ := two x.property
    by_cases h : y ∈ B C S
    · have hh : z ∉ B C S := fun h' => hn ⟨x.val,y,z,x.property,h,h',hyz,e,f⟩
      exact ⟨⟨z,mem_sdiff.mpr ⟨hz,hh⟩⟩,f⟩
    · exact ⟨⟨y,mem_sdiff.mpr ⟨hy,h⟩⟩,e⟩
  choose f hf using pick
  have hinj : Function.Injective f := by
    intro x y h
    have e := (hf x).symm
    rw [h] at e
    exact Subtype.ext (uniqueNbr (f y).property x.property y.property e (hf y).symm)
  have h := Fintype.card_le_of_injective f hinj
  have hT : (T S).card = 13 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),hS]
    simp [V]
  have hsub : B C S ⊆ T S := filter_subset _ _
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset hsub,hT] at h
  omega

theorem upper_sum (ht : C.CliqueFree 3) (hS : S.card = 10)
    (hxy : C.Adj x y) (hxz : C.Adj x z) :
    (A C S x).card + (A C S y ∪ A C S z).card ≤ 10 := by
  have hdis : Disjoint (A C S x) (A C S y ∪ A C S z) := by
    refine disjoint_left.mpr ?_
    intro i hi hu
    have e := (mem_filter.mp hi).2
    rcases mem_union.mp hu with h|h
    · exact tri ht hxy e (mem_filter.mp h).2
    · exact tri ht hxz e (mem_filter.mp h).2
  rw [← card_union_of_disjoint hdis,← hS]
  exact card_le_card (union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))

theorem four_le (ht : C.CliqueFree 3) (hS : S.card = 10) (clean : Clean C S)
    (hx : x ∈ B C S) : (A C S x).card ≤ 4 := by
  obtain ⟨y,z,hy,hz,hyz,e,f⟩ := two hx
  have h := clean y z (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).2 hyz
  have hn := tri ht e f
  have h₁ := upper_sum ht hS e f
  have h₂ := card_union_add_card_inter (A C S y) (A C S z)
  have h₃ := card_le_card (show A C S y ∩ A C S z ⊆ A C S y from inter_subset_left)
  have h₄ := card_le_card (show A C S y ∩ A C S z ⊆ A C S z from inter_subset_right)
  have hlo : ¬ ((A C S y).card ≤ 3 ∧ (A C S z).card ≤ 4) := fun hp => h (.inl hp)
  have hro : ¬ ((A C S z).card ≤ 3 ∧ (A C S y).card ≤ 4) := fun hp => h (.inr (.inl hp))
  by_contra hh
  apply h
  exact .inr (.inr ⟨hn,by omega⟩)

theorem four (ht : C.CliqueFree 3) (hS : S.card = 10) (clean : Clean C S)
    (hx : x ∈ B C S) (hy : y ∈ B C S) (hne : x ≠ y) : (A C S x).card = 4 := by
  have h := clean x y (outside hx) (outside hy) hne
  have h₁ := four_le ht hS clean hx
  have h₂ := four_le ht hS clean hy
  omega

theorem split_path (ht : C.CliqueFree 3) (hS : S.card = 10) (clean : Clean C S)
    (hx : x ∈ B C S) (hy : y ∈ B C S) (hz : z ∈ B C S)
    (hyz : y ≠ z) (e : C.Adj x y) (f : C.Adj x z) :
    (A C S x).card = 4 ∧ (A C S y).card = 4 ∧ (A C S z).card = 4 ∧
      (A C S y ∩ A C S z).card = 2 := by
  have h₁ := four ht hS clean hx hy e.ne
  have h₂ := four ht hS clean hy hx e.ne.symm
  have h₃ := four ht hS clean hz hx f.ne.symm
  have h := clean y z (outside hy) (outside hz) hyz
  have hu := upper_sum ht hS e f
  have hi := card_union_add_card_inter (A C S y) (A C S z)
  have hlt : ¬ 3 ≤ (A C S y ∩ A C S z).card :=
    fun hs => h (.inr (.inr ⟨tri ht e f,.inr ⟨h₂,h₃,hs⟩⟩))
  exact ⟨h₁,h₂,h₃,by omega⟩

theorem block {D : Finset V} {n : ℕ} (hd : D.card = n) :
    ∃ g : Fin n ↪ V, ∀ i, g i ∈ D := by
  let e : Fin n ≃ ↥D := Fintype.equivOfCardEq (by simp [hd])
  exact ⟨⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩,fun i => (e i).property⟩

theorem two_diff {P Q : Finset V} (hp : P.card = 4) (h : (P ∩ Q).card = 2) :
    (P \ Q).card = 2 := by
  have hh : P \ Q = P \ (P ∩ Q) := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [hh,card_sdiff_of_subset inter_subset_left,hp,h]

def Region (X Y Z : Finset V) (g : Fin 10 → V) : Prop :=
  ∀ i, (g i ∈ X ↔ i.val < 4) ∧ (g i ∈ Y ↔ 4 ≤ i.val ∧ i.val < 8) ∧
    (g i ∈ Z ↔ 6 ≤ i.val)

set_option maxHeartbeats 1200000 in
theorem locate {X Y Z : Finset V} (hX : X.card = 4) (hY : Y.card = 4)
    (hZ : Z.card = 4) (hi : (Y ∩ Z).card = 2)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) :
    ∃ g : Fin 10 ↪ V, Region X Y Z g := by
  obtain ⟨a,ha⟩ := block hX
  obtain ⟨b,hb⟩ := block (two_diff hY hi)
  obtain ⟨c,hc⟩ := block hi
  obtain ⟨d,hd⟩ := block (two_diff hZ (by rw [inter_comm]; exact hi))
  let g (i : Fin 10) : V :=
    if h : i.val < 4 then a ⟨i.val,h⟩
    else if h : i.val < 6 then b ⟨i.val-4,by omega⟩
    else if h : i.val < 8 then c ⟨i.val-6,by omega⟩
    else d ⟨i.val-8,by omega⟩
  have hg : Region X Y Z g := by
    intro i
    by_cases hl : i.val < 4
    · have h : g i ∈ X := by simp only [g,dif_pos hl]; exact ha _
      have hn := disjoint_left.mp hxy h
      have hm := disjoint_left.mp hxz h
      simp only [h,hn,hm,true_iff,false_iff]
      omega
    by_cases hm : i.val < 6
    · have h : g i ∈ Y \ Z := by simp only [g,dif_neg hl,dif_pos hm]; exact hb _
      obtain ⟨hy,hz⟩ := mem_sdiff.mp h
      have hn := disjoint_left.mp hxy.symm hy
      simp only [hy,hz,hn,true_iff,false_iff]
      omega
    by_cases hh : i.val < 8
    · have h : g i ∈ Y ∩ Z := by simp only [g,dif_neg hl,dif_neg hm,dif_pos hh]; exact hc _
      obtain ⟨hy,hz⟩ := mem_inter.mp h
      have hn := disjoint_left.mp hxy.symm hy
      simp only [hy,hz,hn,true_iff,false_iff]
      omega
    · have h : g i ∈ Z \ Y := by simp only [g,dif_neg hl,dif_neg hm,dif_neg hh]; exact hd _
      obtain ⟨hz,hy⟩ := mem_sdiff.mp h
      have hn := disjoint_left.mp hxz.symm hz
      simp only [hy,hz,hn,true_iff,false_iff]
      omega
  have inj : Function.Injective g := by
    intro i j e
    have hp := hg i
    rw [e] at hp
    have h₁ := hp.1.symm.trans (hg j).1
    have h₂ := hp.2.1.symm.trans (hg j).2.1
    have h₃ := hp.2.2.symm.trans (hg j).2.2
    apply Fin.ext
    by_cases hi : i.val < 4
    · have hj : j.val < 4 := by omega
      simp only [g,dif_pos hi,dif_pos hj] at e
      exact congrArg (fun z : Fin 4 => z.val) (a.injective e)
    have hj : ¬j.val < 4 := by omega
    by_cases hi' : i.val < 6
    · have hj' : j.val < 6 := by omega
      simp only [g,dif_neg hi,dif_neg hj,dif_pos hi',dif_pos hj'] at e
      have h : i.val-4 = j.val-4 := congrArg Fin.val (b.injective e)
      omega
    have hj' : ¬j.val < 6 := by omega
    by_cases hi'' : i.val < 8
    · have hj'' : j.val < 8 := by omega
      simp only [g,dif_neg hi,dif_neg hj,dif_neg hi',dif_neg hj',dif_pos hi'',dif_pos hj''] at e
      have h : i.val-6 = j.val-6 := congrArg Fin.val (c.injective e)
      omega
    · have hj'' : ¬j.val < 8 := by omega
      simp only [g,dif_neg hi,dif_neg hj,dif_neg hi',dif_neg hj',dif_neg hi'',dif_neg hj''] at e
      have h : i.val-8 = j.val-8 := congrArg Fin.val (d.injective e)
      omega
  exact ⟨⟨g,inj⟩,hg⟩

theorem extend (g : Fin 10 ↪ V) (hg : ∀ i, g i ∈ S)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ f : Fin 13 ↪ V, (∀ i, f (Fin.castAdd 3 i) = g i) ∧
      f 10 = x ∧ f 11 = y ∧ f 12 = z := by
  let h : Fin 3 → V := ![x,y,z]
  have hinj : Function.Injective h := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp [h,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm] at e ⊢
  have hout (i : Fin 3) : h i ∉ S := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have ne (i : Fin 10) (j : Fin 3) : g i ≠ h j :=
    fun e => hout j (e ▸ hg i)
  let f : Fin 13 → V := fun i => Fin.addCases (m:=10) (n:=3) (motive:=fun _ => V) g h i
  have hl (i : Fin 10) : f (i.castAdd 3) = g i := Fin.addCases_left _
  have hr (i : Fin 3) : f (Fin.natAdd 10 i) = h i := Fin.addCases_right _
  refine ⟨⟨f,?_⟩,hl,hr 0,hr 1,hr 2⟩
  intro i j e
  cases i using Fin.addCases (m:=10) (n:=3) <;> cases j using Fin.addCases (m:=10) (n:=3)
  · rw [hl,hl] at e
    exact congrArg (Fin.castAdd 3) (g.injective e)
  · rw [hl,hr] at e
    exact (ne _ _ e).elim
  · rw [hr,hl] at e
    exact (ne _ _ e.symm).elim
  · rw [hr,hr] at e
    exact congrArg (Fin.natAdd 10) (hinj e)

abbrev edge (i j : ℕ) : Prop :=
  (j = 10 ∧ i < 4) ∨ (j = 11 ∧ (4 ≤ i ∧ i < 8 ∨ i = 10)) ∨
    (j = 12 ∧ 6 ≤ i ∧ i ≤ 10)

theorem build (ht : C.CliqueFree 3) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set V))
    (clean : Clean C S) (hp : Path C S) :
    ∃ f : Fin 13 ↪ V, ∀ i j : Fin 13, i < j → C.Adj (f i) (f j) → edge i.val j.val := by
  obtain ⟨x,y,z,hx,hy,hz,hyz,e,e'⟩ := hp
  obtain ⟨h₁,h₂,h₃,hi⟩ := split_path ht hS clean hx hy hz hyz e e'
  have hdis {w : V} (hw : C.Adj x w) : Disjoint (A C S x) (A C S w) :=
    disjoint_left.mpr (fun _ h k => tri ht hw (mem_filter.mp h).2 (mem_filter.mp k).2)
  obtain ⟨g,hg⟩ := locate h₁ h₂ h₃ hi (hdis e) (hdis e')
  have mem (i : Fin 10) : g i ∈ S := by
    obtain ⟨hX,hY,hZ⟩ := hg i
    rcases (show i.val < 4 ∨ (4 ≤ i.val ∧ i.val < 8) ∨ 6 ≤ i.val by omega) with h|h|h
    · exact (mem_filter.mp (hX.mpr h)).1
    · exact (mem_filter.mp (hY.mpr h)).1
    · exact (mem_filter.mp (hZ.mpr h)).1
  obtain ⟨f,fg,fx,fy,fz⟩ := extend g mem (outside hx) (outside hy) (outside hz) e.ne e'.ne hyz
  have pull (i : Fin 13) (hi : i.val < 10) : g ⟨i.val,hi⟩ = f i := (fg ⟨i.val,hi⟩).symm
  have member (i : Fin 13) (hi : i.val < 10) : f i ∈ S := by rw [← pull i hi]; exact mem _
  refine ⟨f,?_⟩
  intro i j hij h
  rcases (show j.val < 10 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with hj|rfl|rfl|rfl
  · exact (hind (member i (by omega)) (member j hj) h.ne h).elim
  · have h' : i.val < 10 := by omega
    rw [fx,← pull i h'] at h
    exact .inl ⟨rfl,(hg ⟨i.val,h'⟩).1.mp (mem_filter.mpr ⟨mem _,h.symm⟩)⟩
  · refine .inr (.inl ⟨rfl,?_⟩)
    by_cases h' : i.val < 10
    · rw [fy,← pull i h'] at h
      exact .inl ((hg ⟨i.val,h'⟩).2.1.mp (mem_filter.mpr ⟨mem _,h.symm⟩))
    · exact .inr (by omega)
  · refine .inr (.inr ⟨rfl,?_⟩)
    rcases (show i.val < 10 ∨ i = 10 ∨ i = 11 by omega) with h'|rfl|rfl
    · rw [fz,← pull i h'] at h
      exact ⟨(hg ⟨i.val,h'⟩).2.2.mp (mem_filter.mpr ⟨mem _,h.symm⟩),by omega⟩
    · decide
    · rw [fy,fz] at h
      exact (tri ht e e' h).elim

def mask (m : Fin 4) : ℕ :=
  ![14855280693082744087392632874,4951760378943817067685560330,
    604831853708092460023990,40564825856395375891792278241302] m

def loc (m : Fin 4) (i : Fin 12) : Fin 13 :=
  let code : ℕ :=
    ![0x28d28608e132c80,0x48c48398255a804,0x188250258839166,0x18820494883b166] m
  ⟨((code >>> (5*i.val)) % 32) % 13, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 5000 in
theorem valid :
    ∀ (m : Fin 4) (i j : Fin 12), i ≠ j →
      loc m i ≠ loc m j ∧
      ((mask m).testBit ((min i j).val*12+(max i j).val) = false →
        ¬ edge (min (loc m i).val (loc m j).val) (max (loc m i).val (loc m j).val)) := by
  decide +kernel

theorem realize {D : SimpleGraph (Fin 12)} (m : Fin 4)
    (f : Fin 13 ↪ V)
    (he : ∀ i j : Fin 13, i < j → C.Adj (f i) (f j) → edge i.val j.val)
    (hD : ∀ i j, D.Adj i j → (mask m).testBit ((min i j).val*12+(max i j).val) = false) :
    D ⊑ Cᶜ := by
  have hi : Function.Injective (loc m) := by
    intro i j e
    by_contra hne
    exact (valid m i j hne).1 e
  refine ⟨⟨⟨f ∘ loc m,?_⟩,f.injective.comp hi⟩⟩
  intro i j hij
  apply (compl_adj C _ _).mpr
  refine ⟨fun h => hij.ne (hi (f.injective h)),?_⟩
  intro hc
  apply (valid m i j hij.ne).2 (hD i j hij)
  rcases lt_or_gt_of_ne (valid m i j hij.ne).1 with h|h
  · have hv := Fin.le_def.mp h.le
    rw [min_eq_left hv,max_eq_right hv]
    exact he _ _ h hc
  · have hv := Fin.le_def.mp h.le
    rw [min_eq_right hv,max_eq_left hv]
    exact he _ _ h hc.symm

end ExteriorPath

open ExteriorPath in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m C T' B' d j I ht _ hS hall
  obtain ⟨S,hcard,hind,hpair⟩ := hS
  have clean : Clean C S := by
    intro x y hx hy hne
    have he : A C S x ∩ A C S y = S.filter (fun u => C.Adj x u ∧ C.Adj y u) := by
      ext i
      simp [A]
      tauto
    rw [he]
    exact hpair x y hx hy hne
  have hp := path_of_seven (C:=C) hcard (hall S hcard hind)
  obtain ⟨f,hf⟩ := build ht hcard hind clean hp
  exact realize m f hf (fun _ _ h => h.2)
