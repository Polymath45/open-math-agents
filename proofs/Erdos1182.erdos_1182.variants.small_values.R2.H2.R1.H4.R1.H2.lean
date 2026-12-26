import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1
-- Credit: @Polymath45
-- H2 := ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →     (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10) →     (∃ (S : Finset (Fin 23)), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧       ∀ x y : Fin 23, x∉S → y∉S → x≠y →         ¬ (((S.filter (C.Adj x)).card≤3 ∧ (S.filter (C.Adj y)).card≤4) ∨           ((S.filter (C.Adj y)).card≤3 ∧ (S.filter (C.Adj x)).card≤4) ∨           (¬C.Adj x y ∧            ((min (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card =               (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card ∧              max (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card≤5) ∨             ((S.filter (C.Adj x)).card=4 ∧ (S.filter (C.Adj y)).card=4 ∧               3≤(S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card))))) →     (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ


/-!
A branch vertex has at least two neighbors outside the fixed independent
ten-set. This proof does not require any lower or upper bound on their
number. In particular it includes configurations with zero branch vertices.

If three branch vertices form a path, the support exclusions force their
three supports to have size four. The endpoints share exactly two points.
This gives four explicit placements on thirteen labels. This part reuses
the support lemmas and placements from our seven-branch-vertex proof.

Otherwise the exterior graph consists of double stars and isolated vertices.
Choose an edge of maximum degree sum. Every other neighbor of either endpoint
is a leaf. Number the two disjoint neighborhoods, starting with the opposite
endpoint in each, then recurse on the remaining vertices. The component
sizes decrease weakly. The endpoints are ordered by degree, so the layout
of these thirteen labels is covered by just 192 lists of pairs. An edgeless
remainder may be padded with disjoint edges. All four placements for each
list are checked by kernel reduction. A table entry packs four witnesses, each
with twelve base-16 digits, in increasing mask order.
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

def Path (C : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ x y z, x ∈ B C S ∧ y ∈ B C S ∧ z ∈ B C S ∧ y ≠ z ∧ C.Adj x y ∧ C.Adj x z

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


namespace DoubleStar

abbrev Layout := List (Nat × Nat)

def layouts : Nat → Nat → Nat → List Layout
  | 0, _, _ => [[]]
  | t+1, n, cap =>
    if n < 2 then [[]] else
    (List.range (min n cap - 1)).flatMap fun i =>
      let size := i+2
      (List.range (size/2)).flatMap fun j =>
        let b := j+1
        (layouts t (n-size) size).map ((size-b,b) :: ·)

def allow : Layout → Nat → Nat → Bool
  | [], _, _ => false
  | (a,b)::r, i, j =>
    if i < a+b then
      decide (i < a ∧ j = a ∨ i = 0 ∧ a ≤ j ∧ j < a+b)
    else allow r (i-(a+b)) (j-(a+b))

def value (m : Nat) : Nat :=
  if m = 0 then 14855280693082744087392632874 else
  if m = 1 then 4951760378943817067685560330 else
  if m = 2 then 604831853708092460023990 else 40564825856395375891792278241302

def index (n : Nat) (m : Fin 4) (i : Fin 12) : Fin 13 :=
  ⟨((n >>> (48*m.val+4*i.val)) % 16) % 13, Nat.mod_lt _ (by decide)⟩

abbrev Valid (r : Layout) (n : Nat) : Prop :=
  ∀ (m : Fin 4) (i j : Fin 12), i < j →
    index n m i ≠ index n m j ∧
    ((value m.val).testBit (i.val*12+j.val) = false →
      allow r (min (index n m i).val (index n m j).val)
        (max (index n m i).val (index n m j).val) = false)

abbrev Checked (s : List (Layout × Nat)) : Prop :=
  ∀ p ∈ s, Valid p.1 p.2

theorem both {s t} (h : Checked s) (k : Checked t) : Checked (s ++ t) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

def part0 : List (Layout × Nat) :=
  [([(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)],0xca9876543210ca3798654210ca5987643210c5a987643210),
   ([(2,1),(1,1),(1,1),(1,1),(1,1),(1,1)],0x10cba9876543106acb987543108cba976543180cba976543),
   ([(2,1),(2,1),(1,1),(1,1),(1,1)],0xc4ba98376102c439ba876102c49ba3781602c94ba3781602),
   ([(2,1),(2,1),(2,1),(1,1),(1,1)],0x47cba9635102764acb9135027a4cb63915024a7cb6391502)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart0 : Checked part0 := by decide +kernel

def part1 : List (Layout × Nat) :=
  [([(2,1),(2,1),(2,1),(2,1)],0x4ca768935102ca9746835102c43a978615024c768a391502),
   ([(3,1),(1,1),(1,1),(1,1),(1,1)],0xc210ba987654c210ba987654c21ba0987654c21ba0987654),
   ([(3,1),(2,1),(1,1),(1,1),(1,1)],0x21cba9087546210acb98754621acb08957462a1cb0895746),
   ([(3,1),(2,1),(2,1),(1,1)],0x8c21ba079546c210ba879546cb82107a59468bc2107a5946)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart1 : Checked part1 := by decide +kernel

def part2 : List (Layout × Nat) :=
  [([(3,1),(2,1),(2,1),(2,1)],0x821bac079546210b8ac7954628710bca594682bac1705946),
   ([(3,1),(3,1),(1,1),(1,1)],0x9c65ba428103c654ba928103c654b9a281309bc6542a1803),
   ([(3,1),(3,1),(2,1),(1,1)],0xc6598a42b1036549cba28103654cba928130c698a5241b03),
   ([(3,1),(3,1),(3,1)],0xc6a547928103ca9685724103ca9678524130ca9678524130)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart2 : Checked part2 := by decide +kernel

def part3 : List (Layout × Nat) :=
  [([(3,1),(3,1),(2,2)],0xc69ab8524103c654b9a28103c654ba928130c654ba928130),
   ([(3,1),(2,2),(1,1),(1,1)],0xc210ba985764c210ba978564c21ba0987564c21ba0987564),
   ([(3,1),(2,2),(2,1),(1,1)],0x21cb098a57642109cba78564219cb08a7564291cb08a7564),
   ([(3,1),(2,2),(3,1)],0xca5674928103ca9875624103ca9876524130ca9876524130)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart3 : Checked part3 := by decide +kernel

def part4 : List (Layout × Nat) :=
  [([(3,1),(2,2),(2,2)],0xc2109ab85764c210b9a78564c2b109a87564cb2109a87564),
   ([(2,2),(1,1),(1,1),(1,1),(1,1)],0xc1ba98765430c159ba876430c17ba9865430c71ba9865430),
   ([(2,2),(2,1),(1,1),(1,1),(1,1)],0x54cba9871320548acb931720548cba973120584cba973120),
   ([(2,2),(2,1),(2,1),(1,1)],0xc8ba75461320c875ba634120c85ba7463120c58ba7463120)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart4 : Checked part4 := by decide +kernel

def part5 : List (Layout × Nat) :=
  [([(2,2),(2,1),(2,1),(2,1)],0x5ba879146320ba5834971620b54a87963120b5879a463120),
   ([(2,2),(3,1),(1,1),(1,1)],0xc654ba981320c654ba938120c65ba4983120c65ba4983120),
   ([(2,2),(3,1),(2,1),(1,1)],0x65cb498a13206549cba38120659cb48a3120695cb48a3120),
   ([(2,2),(3,1),(3,1)],0xca1230968547ca9831260547ca9832160574ca9832160574)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart5 : Checked part5 := by decide +kernel

def part6 : List (Layout × Nat) :=
  [([(2,2),(3,1),(2,2)],0xc6549ab81320c654b9a38120c6b549a83120cb6549a83120),
   ([(2,2),(2,2),(1,1),(1,1)],0xc5ba98741320c579ba831420c57ba9843120c75ba9843120),
   ([(2,2),(2,2),(2,1),(1,1)],0x98cb56741320987c56b31420987cb5643120978cb5643120),
   ([(2,2),(2,2),(3,1)],0xca9856741320ca9875634120ca7985643120c7a985643120)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart6 : Checked part6 := by decide +kernel

def part7 : List (Layout × Nat) :=
  [([(2,2),(2,2),(2,2)],0xc9b856741320c97b56831420c97b85643120c79b85643120),
   ([(4,1),(1,1),(1,1),(1,1),(1,1)],0x3210cba987653210cba98765321cb0a98765321cb0a98765),
   ([(4,1),(2,1),(1,1),(1,1)],0xc321ba098657c3210ba98657c3b2109a6857cb32109a6857),
   ([(4,1),(2,1),(2,1),(1,1)],0x9321cb08a6573210cb98a6573c92108b6a579c32108b6a57)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart7 : Checked part7 := by decide +kernel

def part8 : List (Layout × Nat) :=
  [([(4,1),(3,1),(1,1),(1,1)],0xa321cb0796583210cba796583210cab79685ac32107b6958),
   ([(4,1),(3,1),(2,1)],0xc32a9b170658c321a097b658c321a907b685c3a9b2716058),
   ([(4,1),(3,1),(3,1)],0x3b2a9c170658321b0ac79658321bc0a79685321bc0a79685),
   ([(4,1),(3,1),(2,2)],0x32abc91706583210cab796583210cba796853210cba79685)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart8 : Checked part8 := by decide +kernel

def part9 : List (Layout × Nat) :=
  [([(4,1),(2,2),(1,1),(1,1)],0x3210cba968753210cba89675321cb0a98675321cb0a98675),
   ([(4,1),(2,2),(2,1)],0xc3210a9b6875c321a098b675c3a2109b8675ca32109b8675),
   ([(4,1),(2,2),(3,1)],0x3267851b0a9c3210867b5a9c3210876b5ac93210876b5ac9),
   ([(4,1),(2,2),(2,2)],0x3210abc968753210cab8967532c10ab986753c210ab98675)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart9 : Checked part9 := by decide +kernel

def part10 : List (Layout × Nat) :=
  [([(4,1),(4,1),(1,1)],0xc8765b3a2140c876b532a104cb38762a14053bc8762a1405),
   ([(4,1),(4,1),(2,1)],0x8765bc3a21408765cb32a10483276bca140538bac7261405),
   ([(4,1),(3,2),(1,1)],0xc321ba079658c321b076a958c3210ba79685cb32107a6958),
   ([(4,1),(3,2),(2,1)],0x321bac0796583210cb76a9583210bac7968532bac1706958)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart10 : Checked part10 := by decide +kernel

def part11 : List (Layout × Nat) :=
  [([(3,2),(1,1),(1,1),(1,1),(1,1)],0x21cba9876540216acb987540218cba976540281cba976540),
   ([(3,2),(2,1),(1,1),(1,1)],0xc2ba98140657c219ba840657c29ba1486057c92ba1486057),
   ([(3,2),(2,1),(2,1),(1,1)],0x92cb4018a6572194cb068a57249cb1806a57942cb1806a57),
   ([(3,2),(3,1),(1,1),(1,1)],0x76cba9524103765acb924103765cba9241307a6cb5291403)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart11 : Checked part11 := by decide +kernel

def part12 : List (Layout × Nat) :=
  [([(3,2),(3,1),(2,1)],0xc76a9b524103c765ba219403c765a9b24130c7a9b6251403),
   ([(3,2),(3,1),(3,1)],0xb7a658924103ba9726815403ba4789625031ba7689524130),
   ([(3,2),(3,1),(2,2)],0x76abc9524103765cab924103765abc924130765abc924130),
   ([(3,2),(2,2),(1,1),(1,1)],0x21cba9406875214acb986075214cba908675241cba908675)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart12 : Checked part12 := by decide +kernel

def part13 : List (Layout × Nat) :=
  [([(3,2),(2,2),(2,1)],0xc2401a9b6875c21a40b89675c2a4019b8675ca24019b8675),
   ([(3,2),(2,2),(3,1)],0xba6785924103ba9867524103ba9678524130ba9678524130),
   ([(3,2),(2,2),(2,2)],0x2140abc9687521c4ab08697521c40ab986752c140ab98675),
   ([(3,2),(4,1),(1,1)],0xc876ba524103c876b521a403c8765ba24130cb87652a1403)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart13 : Checked part13 := by decide +kernel

def part14 : List (Layout × Nat) :=
  [([(3,2),(4,1),(2,1)],0x876bac5241038765cb21a4038765bac2413087bac6251403),
   ([(3,2),(3,2),(1,1)],0xc7ba95624103c769ba524103c76ba9524130c97ba6251403),
   ([(3,2),(3,2),(2,1)],0x7b95ac62410376b92a514c0376495cb2a03179bac6251403),
   ([(5,1),(1,1),(1,1),(1,1)],0xc43210ba9876c43210ba9876c43210ba9876c43210ba9876)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart14 : Checked part14 := by decide +kernel

def part15 : List (Layout × Nat) :=
  [([(5,1),(2,1),(1,1),(1,1)],0x4321cb0a976843210cba976843c210ab79684c3210ab7968),
   ([(5,1),(2,1),(2,1)],0xac432109b768c43210a9b768c4a321907b68ac4321907b68),
   ([(5,1),(3,1),(1,1)],0xbc432108a769c43210b8a769c4321b08a796bc4321807a69),
   ([(5,1),(3,1),(2,1)],0x432bac1807694321b0a8c7694321ba08c79643bac2817069)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart15 : Checked part15 := by decide +kernel

def part16 : List (Layout × Nat) :=
  [([(5,1),(2,2),(1,1)],0xc43210ba7986c43210b9a786c43210ba9786c43210ba9786),
   ([(5,1),(2,2),(2,1)],0x43210bac79864321b0a9c78643b210ac97864b3210ac9786),
   ([(5,1),(4,1),(1,1)],0x43210c9b87a64321c098b76a4c93218b7a609c43218b7a60),
   ([(5,1),(3,2),(1,1)],0x4321cb08a7694321c087ba6943210cb8a7964c32108b7a69)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart16 : Checked part16 := by decide +kernel

def part17 : List (Layout × Nat) :=
  [([(5,1),(5,1)],0xca9874362150ca9847326105c43a98271506ca9843725160),
   ([(5,1),(4,2)],0xc43219807ba6c43291870b6ac49321807a6b9c4321807a6b),
   ([(5,1),(3,3)],0xc432108b7a96c43210ba8796c432108b796ac43210b8a796),
   ([(4,2),(1,1),(1,1),(1,1)],0xc321ba987650c321ba987650c32ba1987650c32ba1987650)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart17 : Checked part17 := by decide +kernel

def part18 : List (Layout × Nat) :=
  [([(4,2),(2,1),(1,1),(1,1)],0x32cba9150768321acb95076832acb15970683a2cb1597068),
   ([(4,2),(2,1),(2,1)],0xac325019b768c32150a9b768c5a321907b68a5c321907b68),
   ([(4,2),(3,1),(1,1)],0x5c32ba180769c321ba580769c321b5a807965bc3218a7069),
   ([(4,2),(3,1),(2,1)],0x532bac180769321b50c8a76932150cb8a79653bac2817069)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart18 : Checked part18 := by decide +kernel

def part19 : List (Layout × Nat) :=
  [([(4,2),(2,2),(1,1)],0xc321ba507986c321ba590786c32ba1509786c32ba1509786),
   ([(4,2),(2,2),(2,1)],0x32501bac7986321b50c9a78632b501ac97863b2501ac9786),
   ([(4,2),(4,1),(1,1)],0x98cb732615409876cb3251049c38762b14053c98762b1405),
   ([(4,2),(3,2),(1,1)],0x32cb5018a7693215cb08a769321cb508a796352cb1807a69)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart19 : Checked part19 := by decide +kernel

def part20 : List (Layout × Nat) :=
  [([(4,2),(5,1)],0xca9873261540ca9837216504ca39872614053ca987261405),
   ([(4,2),(4,2)],0xc9b683271540c987b6325104cb39872614053bc987261405),
   ([(4,2),(3,3)],0xc321508b7a96c32150ba8796c325018b796ac32501b8a796),
   ([(3,3),(1,1),(1,1),(1,1)],0xc2ba98176540c219ba876540c29ba1785640c92ba1785640)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart20 : Checked part20 := by decide +kernel

def part21 : List (Layout × Nat) :=
  [([(3,3),(2,1),(1,1),(1,1)],0x72cba9168540217acb9568402a7cb16958407a2cb1695840),
   ([(3,3),(2,1),(2,1)],0x7c2a9b168540c21a79b68540c7621ab958407ca9b2615840),
   ([(3,3),(3,1),(1,1)],0xc876ba251430c876ba542130c87ba6251304c87ba6524130),
   ([(3,3),(3,1),(2,1)],0x876bac251430876b5ac421308726bac5130487bac6524130)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart21 : Checked part21 := by decide +kernel

def part22 : List (Layout × Nat) :=
  [([(3,3),(2,2),(1,1)],0x9c21ba786540c217ba896540c29ba18756409c2ba1875640),
   ([(3,3),(2,2),(2,1)],0x921bac786540219b7ac586402981bac7564092bac1875640),
   ([(3,3),(4,1),(1,1)],0x9876cb2514309876cb542130987cb6251304987cb6524130),
   ([(3,3),(3,2),(1,1)],0x87cba625143087a2cb541630872cba6513048a7cb2563140)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart22 : Checked part22 := by decide +kernel

def part23 : List (Layout × Nat) :=
  [([(3,3),(5,1)],0xca9876251430ca9876542130ca9876251304ca9876524130),
   ([(3,3),(4,2)],0xc987b6251430c987b6542130c98b67251304c98b67524130),
   ([(3,3),(3,3)],0xc87ba6251430c87b5a642130c827ba651304c8ba67524130),
   ([(6,1),(1,1),(1,1),(1,1)],0x543210cba987543210cba987543210cba987543210cba987)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart23 : Checked part23 := by decide +kernel

def part24 : List (Layout × Nat) :=
  [([(6,1),(2,1),(1,1)],0xc543210ba879c543210ba879c54321b08a79c54321b08a79),
   ([(6,1),(2,1),(2,1)],0xb543210ac879543210bac87954b321a08c79b54321a08c79),
   ([(6,1),(3,1),(1,1)],0xc5432109b87a543210c9b87a54321c09b8a7c54321908b7a),
   ([(6,1),(2,2),(1,1)],0x543210cb8a97543210cab897543210cba897543210cba897)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart24 : Checked part24 := by decide +kernel

def part25 : List (Layout × Nat) :=
  [([(6,1),(4,1)],0xc54321a098b7c54321a9087bc5a432918b70ac5432918b70),
   ([(6,1),(3,2)],0xc5432109b87ac54321980b7ac5432109b8a7c54321908b7a),
   ([(6,1),(5,1)],0x54321ba098c75432b1a9087c5ba432918c705432ba19c807),
   ([(6,1),(4,2)],0x54321a908cb75432a1980c7b54a321908b7ca54321908b7c)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart25 : Checked part25 := by decide +kernel

def part26 : List (Layout × Nat) :=
  [([(6,1),(3,3)],0x5432109c8ba7543210cb98a75432109c8a7b543210c9b8a7),
   ([(5,2),(1,1),(1,1),(1,1)],0x4321cba987604321cba98760432cb1a98760432cb1a98760),
   ([(5,2),(2,1),(1,1)],0xc432ba160879c4321ba60879c4b3216a8079cb43216a8079),
   ([(5,2),(2,1),(2,1)],0xb432601ac879432160bac87946b321a08c79b64321a08c79)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart26 : Checked part26 := by decide +kernel

def part27 : List (Layout × Nat) :=
  [([(5,2),(3,1),(1,1)],0x6432cb19087a4321cb69087a4321c6b908a76c43219b807a),
   ([(5,2),(2,2),(1,1)],0x4321cb608a974321cb6a0897432cb160a897432cb160a897),
   ([(5,2),(4,1)],0xc43216a098b7c43261a9087bc6a432908b71a6c432908b71),
   ([(5,2),(3,2)],0xc4326019b87ac43261980b7ac4321609b8a7c64321908b7a)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart27 : Checked part27 := by decide +kernel

def part28 : List (Layout × Nat) :=
  [([(5,2),(5,1)],0xba9874362150ba9847326105b43a98271506ba9843725160),
   ([(5,2),(4,2)],0x43602a918cb7432160a9c87b46a321908b7ca64321908b7c),
   ([(5,2),(3,3)],0x4321609c8ba7432160cb98a74326019c8a7b432601c9b8a7),
   ([(4,3),(1,1),(1,1),(1,1)],0x32cba9187650321acb98765032acb18967503a2cb1896750)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart28 : Checked part28 := by decide +kernel

def part29 : List (Layout × Nat) :=
  [([(4,3),(2,1),(1,1)],0x8c32ba179650c321ba879650cb83217a69508bc3217a6950),
   ([(4,3),(2,1),(2,1)],0x832bac179650321b8ac7965038721bca695083bac2716950),
   ([(4,3),(3,1),(1,1)],0xc3265019b87a3216cb09587a321cb06958a7c36502918b7a),
   ([(4,3),(2,2),(1,1)],0xa321cb8976503218cb9a765032acb1986750a32cb1986750)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart29 : Checked part29 := by decide +kernel

def part30 : List (Layout × Nat) :=
  [([(4,3),(4,1)],0xca9873261540ca9837216504ca39872614053ca987261405),
   ([(4,3),(3,2)],0xc3265019b87ac32106985b7ac3216509b8a7c36502918b7a),
   ([(4,3),(5,1)],0xba9873261540ba9837216504ba39872614053ba987261405),
   ([(4,3),(4,2)],0xa9c783261540a986c7325104a93c782614053a9c78261405)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart30 : Checked part30 := by decide +kernel

def part31 : List (Layout × Nat) :=
  [([(4,3),(3,3)],0x3216509c8ba73216c50b98a73291650c8a7b326501c9b8a7),
   ([(7,1),(1,1),(1,1)],0xc6543210ba98c6543210ba98c6543210ba98c6543210ba98),
   ([(7,1),(2,1),(1,1)],0x6543210cb98a6543210cb98a654321c09b8a654321c09b8a),
   ([(7,1),(3,1)],0xc654321a098bc654321a098bc654321a09b8c65432a1908b)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart31 : Checked part31 := by decide +kernel

def part32 : List (Layout × Nat) :=
  [([(7,1),(2,2)],0xc65432109ba8c654321b09a8c6543210b9a8c6543210b9a8),
   ([(7,1),(4,1)],0x654321b0a9c8654321ba098c65b432a19c80b65432a19c80),
   ([(7,1),(3,2)],0x6543210ac98b654321a90c8b6543210ac9b8654321a09c8b),
   ([(6,2),(1,1),(1,1)],0xc54321ba9870c54321ba9870c54321ba9870c54321ba9870)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart32 : Checked part32 := by decide +kernel

def part33 : List (Layout × Nat) :=
  [([(6,2),(2,1),(1,1)],0x5432cb17098a54321cb7098a54c3217b908a5c43217b908a),
   ([(6,2),(3,1)],0x7c54321a098bc543217a098bc543271a09b87c5432a1908b),
   ([(6,2),(2,2)],0xc54321709ba8c543217b09a8c5432170b9a8c5432170b9a8),
   ([(6,2),(4,1)],0x543217b0a9c8543271ba098c57b432a09c81b75432a09c81)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart33 : Checked part33 := by decide +kernel

def part34 : List (Layout × Nat) :=
  [([(6,2),(3,2)],0x5432701ac98b543271a90c8b5432170ac9b8574321a09c8b),
   ([(5,3),(1,1),(1,1)],0xc432ba198760c4321ba98760c4b3219a7860cb43219a7860),
   ([(5,3),(2,1),(1,1)],0x9432cb18a7604321cb98a7604c93218b7a609c43218b7a60),
   ([(5,3),(3,1)],0xc437602a198bc432716a098bc432761a09b8c47603a2918b)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart34 : Checked part34 := by decide +kernel

def part35 : List (Layout × Nat) :=
  [([(5,3),(2,2)],0xbc43219a8760c432b19a8760c4b321a97860bc4321a97860),
   ([(5,3),(4,1)],0x432170b6a9c8432107ba698c4ba327069c81b47603a29c81),
   ([(5,3),(3,2)],0x4327601ac98b432107a96c8b4321760ac9b8437602a19c8b),
   ([(4,4),(1,1),(1,1)],0x9c32ba178650c321ba978650c321b9a786059bc3217a6850)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart35 : Checked part35 := by decide +kernel

def part36 : List (Layout × Nat) :=
  [([(4,4),(2,1),(1,1)],0xc3298a17b6503219cba78650321cba978605c398a2716b50),
   ([(4,4),(3,1)],0xca398b271650c32a19b78650c32ab1978605c32ab1978605),
   ([(4,4),(2,2)],0xc39ab8271650c321b9a78650c321ba978605c321ba978605),
   ([(4,4),(4,1)],0xba9837625401ba9378652140ba79836240517ba983624051)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart36 : Checked part36 := by decide +kernel

def part37 : List (Layout × Nat) :=
  [([(4,4),(3,2)],0x3ac89b271650321ac9b78650321abc978605321abc978605),
   ([(8,1),(1,1),(1,1)],0x76543210cba976543210cba976543210cba976543210cba9),
   ([(8,1),(2,1)],0xc76543210a9bc76543210a9bc7654321a09bc7654321a09b),
   ([(8,1),(3,1)],0x7654321b0a9c7654321b0a9c7654321b0ac9765432b1a09c)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart37 : Checked part37 := by decide +kernel

def part38 : List (Layout × Nat) :=
  [([(8,1),(2,2)],0x76543210acb97654321c0ab976543210cab976543210cab9),
   ([(7,2),(1,1),(1,1)],0x654321cba980654321cba980654321cba980654321cba980),
   ([(7,2),(2,1)],0xc65432180a9bc65432180a9bc6543281a09bc6543281a09b),
   ([(7,2),(3,1)],0x8654321b0a9c6543218b0a9c6543281b0ac9865432b1a09c)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart38 : Checked part38 := by decide +kernel

def part39 : List (Layout × Nat) :=
  [([(7,2),(2,2)],0x65432180acb96543218c0ab965432180cab965432180cab9),
   ([(6,3),(1,1),(1,1)],0x5432cb1a987054321cba987054c321ab89705c4321ab8970),
   ([(6,3),(2,1)],0xac543219b870c54321a9b870c5a432918b70ac5432918b70),
   ([(6,3),(3,1)],0x5438702b1a9c5432817b0a9c5432871b0ac9548703b2a19c)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart39 : Checked part39 := by decide +kernel

def part40 : List (Layout × Nat) :=
  [([(6,3),(2,2)],0xc54321ab98705432c1ab987054c321ba8970c54321ba8970),
   ([(5,4),(1,1),(1,1)],0xa432cb1897604321cba897604321cab89706ac43218b7960),
   ([(5,4),(2,1)],0xc43a9b281760c432a198b760c432a918b706c4a9b3827160),
   ([(5,4),(3,1)],0x4b3a9c281760432b1ac89760432bc1a89706432bc1a89706)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart40 : Checked part40 := by decide +kernel

def part41 : List (Layout × Nat) :=
  [([(5,4),(2,2)],0x43abc92817604321cab897604321cba897064321cba89706),
   ([(9,1),(1,1)],0xc876543210bac876543210bac876543210bac876543210ba),
   ([(9,1),(2,1)],0x876543210bac876543210bac87654321b0ac87654321b0ac),
   ([(8,2),(1,1)],0xc7654321ba90c7654321ba90c7654321ba90c7654321ba90)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart41 : Checked part41 := by decide +kernel

def part42 : List (Layout × Nat) :=
  [([(8,2),(2,1)],0x765432190bac765432190bac76543291b0ac76543291b0ac),
   ([(7,3),(1,1)],0xc654321ba980c654321ba980c65432b19a80c65432b19a80),
   ([(7,3),(2,1)],0xb654321ac980654321bac98065b432a19c80b65432a19c80),
   ([(6,4),(1,1)],0xbc543219a870c54321b9a870c5432b19a807bc5432918a70)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart42 : Checked part42 := by decide +kernel

def part43 : List (Layout × Nat) :=
  [([(6,4),(2,1)],0x543bac2918705432b1a9c8705432ba19c80754bac3928170),
   ([(5,5),(1,1)],0xc4321b9a8706c432b198a760cb94328a70619bc4328a7061),
   ([(5,5),(2,1)],0x4321bc9a87064321cb98a76049832bca706194bac3827061),
   ([(10,1),(1,1)],0x9876543210cb9876543210cb9876543210cb9876543210cb)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart43 : Checked part43 := by decide +kernel

def part44 : List (Layout × Nat) :=
  [([(9,2),(1,1)],0x87654321cba087654321cba087654321cba087654321cba0),
   ([(8,3),(1,1)],0x7654321cba907654321cba90765432c1ab90765432c1ab90),
   ([(7,4),(1,1)],0xc654321ab980654321cab98065432c1ab908c65432a19b80),
   ([(6,5),(1,1)],0x54321cab98075432c1a9b8705ca4329b8071ac54329b8071)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart44 : Checked part44 := by decide +kernel

def part45 : List (Layout × Nat) :=
  [([(11,1)],0xca9876543210ca9876543210ca9876543210ca9876543210),
   ([(10,2)],0xc987654321b0c987654321b0c987654321b0c987654321b0),
   ([(9,3)],0xc87654321ba0c87654321ba0c8765432b1a0c8765432b1a0),
   ([(8,4)],0xc765432b1a90c765432b1a90c765432b1a09c76543b2a190)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart45 : Checked part45 := by decide +kernel

def part46 : List (Layout × Nat) :=
  [([(7,5)],0xc65432b1a908c65432ba1980c6b543a29081bc6543a29081),
   ([(6,6)],0xc5432ba19807c543b2a91870cba543928071c543ba290817),
   ([(12,1)],0xba9876543210ba9876543210ba9876543210ba9876543210),
   ([(11,2)],0xa987654321c0a987654321c0a987654321c0a987654321c0)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart46 : Checked part46 := by decide +kernel

def part47 : List (Layout × Nat) :=
  [([(10,3)],0x987654321cb0987654321cb098765432c1b098765432c1b0),
   ([(9,4)],0x8765432c1ba08765432c1ba08765432c1b0a876543c2b1a0),
   ([(8,5)],0x765432c1ba09765432cb1a9076c543b2a091c76543b2a091),
   ([(7,6)],0x65432cb1a9086543c2ba19806cb543a290816543cb2a0918)]
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart47 : Checked part47 := by decide +kernel

def table := (((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ (part9 ++ (part10 ++ part11)))) ++ (((part12 ++ (part13 ++ part14)) ++ (part15 ++ (part16 ++ part17))) ++ ((part18 ++ (part19 ++ part20)) ++ (part21 ++ (part22 ++ part23))))) ++ ((((part24 ++ (part25 ++ part26)) ++ (part27 ++ (part28 ++ part29))) ++ ((part30 ++ (part31 ++ part32)) ++ (part33 ++ (part34 ++ part35)))) ++ (((part36 ++ (part37 ++ part38)) ++ (part39 ++ (part40 ++ part41))) ++ ((part42 ++ (part43 ++ part44)) ++ (part45 ++ (part46 ++ part47))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem same : table.map Prod.fst = layouts 13 13 13 := by decide +kernel

theorem allChecked : Checked table := (both (both (both (both (both hpart0 (both hpart1 hpart2)) (both hpart3 (both hpart4 hpart5))) (both (both hpart6 (both hpart7 hpart8)) (both hpart9 (both hpart10 hpart11)))) (both (both (both hpart12 (both hpart13 hpart14)) (both hpart15 (both hpart16 hpart17))) (both (both hpart18 (both hpart19 hpart20)) (both hpart21 (both hpart22 hpart23))))) (both (both (both (both hpart24 (both hpart25 hpart26)) (both hpart27 (both hpart28 hpart29))) (both (both hpart30 (both hpart31 hpart32)) (both hpart33 (both hpart34 hpart35)))) (both (both (both hpart36 (both hpart37 hpart38)) (both hpart39 (both hpart40 hpart41))) (both (both hpart42 (both hpart43 hpart44)) (both hpart45 (both hpart46 hpart47))))))

theorem covered {r : Layout} (hr : r ∈ layouts 13 13 13) : ∃ n, Valid r n := by
  rw [← same] at hr
  obtain ⟨⟨r',n⟩,hn,h⟩ := List.mem_map.mp hr
  subst r
  exact ⟨n,allChecked _ hn⟩

end DoubleStar

namespace DoubleStar

theorem layouts_cons {t n cap a b : Nat} {r : Layout} (hb : 1 ≤ b) (ha : b ≤ a)
    (hs : a+b ≤ n) (hc : a+b ≤ cap)
    (hr : r ∈ layouts t (n-(a+b)) (a+b)) :
    (a,b)::r ∈ layouts (t+1) n cap := by
  rw [layouts,if_neg (by omega : ¬ n < 2)]
  apply List.mem_flatMap.mpr
  refine ⟨a+b-2,List.mem_range.mpr (by omega),?_⟩
  rw [show a+b-2+2 = a+b by omega]
  apply List.mem_flatMap.mpr
  refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  simp only [show b-1+1 = b by omega,Nat.add_sub_cancel]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

theorem layouts_exist (t n cap : Nat) (hc : 2 ≤ cap) :
    ∃ r, r ∈ layouts t n cap := by
  induction t generalizing n cap with
  | zero => exact ⟨[],by simp [layouts]⟩
  | succ t ih =>
    by_cases hn : n < 2
    · exact ⟨[],by simp [layouts,hn]⟩
    obtain ⟨r,hr⟩ := ih (n-2) 2 (by decide)
    exact ⟨(1,1)::r,layouts_cons (by decide) (by decide) (by omega) hc hr⟩

end DoubleStar

open ExteriorPath
namespace DoubleStar

variable {U S : Finset V} {x y z : V} {C : SimpleGraph V}

def Numbering (U : Finset V) (p : V → ℕ) : Prop :=
  Set.InjOn p U ∧ ∀ i ∈ U, p i < U.card

theorem numbered (U : Finset V) : ∃ p, Numbering U p := by
  let e : ↥U ≃ Fin U.card := Fintype.equivOfCardEq (by simp)
  let p (i : V) := if h : i ∈ U then (e ⟨i,h⟩).val else 0
  refine ⟨p,?_,?_⟩
  · intro i hi j hj h
    change i ∈ U at hi
    change j ∈ U at hj
    simp only [p,dif_pos hi,dif_pos hj] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  · intro i hi
    simp only [p,dif_pos hi]
    exact (e ⟨i,hi⟩).isLt

theorem first (hx : x ∈ U) : ∃ p, Numbering U p ∧ p x = 0 := by
  obtain ⟨p,h⟩ := numbered (U.erase x)
  let q (i : V) := if i = x then 0 else p i + 1
  refine ⟨q,⟨?_,?_⟩,by simp [q]⟩
  · intro i hi j hj he
    by_cases h₁ : i = x
    · by_cases h₂ : j = x
      · exact h₁.trans h₂.symm
      · simp [q,h₁,h₂] at he
    · by_cases h₂ : j = x
      · simp [q,h₁,h₂] at he
      · simp only [q,if_neg h₁,if_neg h₂,Nat.add_right_cancel_iff] at he
        exact h.1 (mem_erase.mpr ⟨h₁,hi⟩) (mem_erase.mpr ⟨h₂,hj⟩) he
  · intro i hi
    have hpos := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
    by_cases hix : i = x
    · simpa [q,hix] using hpos
    have hp := h.2 i (mem_erase.mpr ⟨hix,hi⟩)
    rw [card_erase_of_mem hx] at hp
    simp only [q,if_neg hix]
    omega

noncomputable abbrev N (C : SimpleGraph V) (U : Finset V) (x : V) : Finset V := A C U x

def Peak (C : SimpleGraph V) (U : Finset V) (x y : V) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, C.Adj i j →
    (N C U i).card + (N C U j).card ≤ (N C U x).card + (N C U y).card

theorem choosePeak (he : ∃ x ∈ U, ∃ y ∈ U, C.Adj x y) :
    ∃ x ∈ U, ∃ y ∈ U, C.Adj x y ∧ Peak C U x y ∧
      (N C U y).card ≤ (N C U x).card := by
  let E := (U ×ˢ U).filter (fun e => C.Adj e.1 e.2)
  have hE : E.Nonempty := by
    obtain ⟨x,hx,y,hy,h⟩ := he
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩⟩
  obtain ⟨⟨x,y⟩,hxy,h⟩ := exists_max_image E
    (fun e => (N C U e.1).card + (N C U e.2).card) hE
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
  have e : C.Adj x y := (mem_filter.mp hxy).2
  have peak : Peak C U x y := by
    intro i hi j hj he
    exact h (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he⟩)
  rcases le_total (N C U y).card (N C U x).card with h'|h'
  · exact ⟨x,hx,y,hy,e,peak,h'⟩
  · refine ⟨y,hy,x,hx,e.symm,?_,h'⟩
    intro i hi j hj he
    rw [add_comm (N C U y).card]
    exact peak i hi j hj he

theorem branch (hs : U ⊆ T S) (hx : x ∈ U) (hd : 2 ≤ (N C U x).card) :
    x ∈ B C S := by
  refine mem_filter.mpr ⟨hs hx,hd.trans (card_le_card ?_)⟩
  intro y hy
  obtain ⟨h,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hs h,e⟩

theorem swept (hs : U ⊆ T S) (hn : ¬ Path C S)
    (hx : x ∈ U) (hy : y ∈ U) (e : C.Adj x y) (h : Peak C U x y)
    {p q : V} (hp : p ∈ N C U x) (hq : q ∈ U) (epq : C.Adj p q) :
    p = y ∨ q = x := by
  by_cases he : p = y
  · exact .inl he
  by_cases hf : q = x
  · exact .inr hf
  obtain ⟨hpu,exp⟩ := mem_filter.mp hp
  have h₁ : 1 < (N C U x).card :=
    one_lt_card.mpr ⟨p,hp,y,mem_filter.mpr ⟨hy,e⟩,he⟩
  have h₂ : 1 < (N C U p).card :=
    one_lt_card.mpr ⟨q,mem_filter.mpr ⟨hq,epq⟩,x,mem_filter.mpr ⟨hx,exp.symm⟩,hf⟩
  have h₃ : 1 < (N C U y).card := by
    have h₄ := h x hx p hpu exp
    omega
  exact (hn ⟨x,p,y,branch hs hx h₁,branch hs hpu h₂,branch hs hy h₃,he,exp,e⟩).elim

theorem Peak.swap (h : Peak C U x y) : Peak C U y x := by
  intro i hi j hj he
  rw [add_comm (N C U y).card]
  exact h i hi j hj he

theorem degree_mono {W : Finset V} (hw : W ⊆ U) (x : V) :
    (N C W x).card ≤ (N C U x).card := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨hw (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

def Fits (C : SimpleGraph V) (U : Finset V) (r : Layout) (p : V → ℕ) : Prop :=
  Numbering U p ∧ ∀ i ∈ U, ∀ j ∈ U, p i < p j → C.Adj i j → allow r (p i) (p j) = true

set_option maxHeartbeats 1400000 in
theorem join {X Y : Finset V} {r : Layout} {p : V → ℕ}
    (hy : y ∈ X) (hx : x ∈ Y) (hd : Disjoint X Y) (hu : X ∪ Y ⊆ U)
    (hc : ∀ i ∈ X, ∀ j ∈ U, C.Adj i j → j ∈ Y ∧ (i = y ∨ j = x))
    (hc' : ∀ i ∈ Y, ∀ j ∈ U, C.Adj i j → j ∈ X)
    (hp : Fits C (U \ (X ∪ Y)) r p) :
    ∃ q, Fits C U ((X.card,Y.card)::r) q := by
  obtain ⟨a,ha,hay⟩ := first hy
  obtain ⟨b,hb,hbx⟩ := first hx
  let k := X.card + Y.card
  let W := U \ (X ∪ Y)
  have hk : k ≤ U.card := (card_union_of_disjoint hd).symm.le.trans (card_le_card hu)
  have hw : W.card = U.card - k := by
    unfold W k
    rw [card_sdiff_of_subset hu,card_union_of_disjoint hd]
  let q (i : V) := if i ∈ X then a i else if i ∈ Y then X.card + b i else k + p i
  have qx (i : V) (hi : i ∈ X) : q i = a i := if_pos hi
  have qy (i : V) (hi : i ∈ Y) : q i = X.card + b i := by
    simp only [q,if_neg (disjoint_left.mp hd.symm hi),if_pos hi]
  have qw (i : V) (hi : i ∈ W) : q i = k + p i := by
    have hn := (mem_sdiff.mp hi).2
    have hx' : i ∉ X := fun h => hn (mem_union_left _ h)
    have hy' : i ∉ Y := fun h => hn (mem_union_right _ h)
    simp only [q,if_neg hx',if_neg hy']
  have cat (i : V) (hi : i ∈ U) :
      (i ∈ X ∧ q i < X.card) ∨
      (i ∈ Y ∧ X.card ≤ q i ∧ q i < k) ∨
      (i ∈ W ∧ k ≤ q i ∧ q i < U.card) := by
    by_cases h : i ∈ X
    · exact .inl ⟨h,(qx i h).symm ▸ ha.2 i h⟩
    by_cases h' : i ∈ Y
    · have ht := hb.2 i h'
      refine .inr (.inl ⟨h',?_⟩)
      rw [qy i h']
      unfold k
      omega
    · have hm : i ∈ W := mem_sdiff.mpr ⟨hi,fun ht => (mem_union.mp ht).elim h h'⟩
      have ht := hp.1.2 i hm
      change p i < W.card at ht
      rw [hw] at ht
      refine .inr (.inr ⟨hm,?_⟩)
      rw [qw i hm]
      omega
  have hle : X.card ≤ k := Nat.le_add_right _ _
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · intro i hi j hj h
    rcases cat i hi with ⟨hi',hi₀⟩ | ⟨hi',hi₀,hi₁⟩ | ⟨hi',hi₀,hi₁⟩ <;>
      rcases cat j hj with ⟨hj',hj₀⟩ | ⟨hj',hj₀,hj₁⟩ | ⟨hj',hj₀,hj₁⟩ <;> try omega
    · rw [qx i hi',qx j hj'] at h
      exact ha.1 hi' hj' h
    · rw [qy i hi',qy j hj'] at h
      exact hb.1 hi' hj' (Nat.add_left_cancel h)
    · rw [qw i hi',qw j hj'] at h
      exact hp.1.1 hi' hj' (Nat.add_left_cancel h)
  · intro i hi
    have := cat i hi
    omega
  · intro i hi j hj hij e
    rcases cat i hi with ⟨hi',hi₀⟩ | ⟨hi',hi₀,hi₁⟩ | ⟨hi',hi₀,hi₁⟩
    · obtain ⟨hj',h⟩ := hc i hi' j hj e
      have ht := hb.2 j hj'
      rw [allow,if_pos (show q i < k by omega),decide_eq_true_eq]
      rcases h with h|h
      · right
        rw [h,qx y hy,hay,qy j hj']
        omega
      · left
        rw [h,qy x hx,hbx,Nat.add_zero]
        exact ⟨hi₀,rfl⟩
    · have hj' := hc' i hi' j hj e
      rw [qx j hj'] at hij
      exact (not_lt_of_ge (le_trans (ha.2 j hj').le hi₀) hij).elim
    · have hj' : j ∈ W := by
        rcases cat j hj with ⟨_,hh⟩ | ⟨_,_,hh⟩ | ⟨hh,_⟩
        · omega
        · omega
        · exact hh
      rw [allow,if_neg (show ¬q i < k by omega),qw i hi',qw j hj']
      change allow r (k+p i-k) (k+p j-k) = true
      rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      rw [qw i hi',qw j hj'] at hij
      exact hp.2 i hi' j hj' (by omega) e

set_option maxHeartbeats 1200000 in
theorem decompose (ht : C.CliqueFree 3) (hn : ¬ Path C S)
    (fuel cap : ℕ) (hc : 2 ≤ cap) (hu : U ⊆ T S) (hf : U.card ≤ fuel)
    (bound : ∀ i ∈ U, ∀ j ∈ U, C.Adj i j → (N C U i).card + (N C U j).card ≤ cap) :
    ∃ r ∈ layouts fuel U.card cap, ∃ p, Fits C U r p := by
  induction fuel generalizing U cap with
  | zero =>
    obtain ⟨p,hp⟩ := numbered U
    refine ⟨[],by simp [layouts],p,hp,?_⟩
    intro i hi
    have hpos := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
    omega
  | succ t ih =>
    by_cases he : ∃ i ∈ U, ∃ j ∈ U, C.Adj i j
    · obtain ⟨x,hx,y,hy,e,peak,ord⟩ := choosePeak he
      let X := N C U x
      let Y := N C U y
      let k := X.card + Y.card
      let W := U \ (X ∪ Y)
      have hsub : X ∪ Y ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
      have hd : Disjoint X Y :=
        disjoint_left.mpr (fun _ h g => tri ht e (mem_filter.mp h).2 (mem_filter.mp g).2)
      have hxy : y ∈ X := mem_filter.mpr ⟨hy,e⟩
      have hyx : x ∈ Y := mem_filter.mpr ⟨hx,e.symm⟩
      have hX := card_pos.mpr (show X.Nonempty from ⟨y,hxy⟩)
      have hY := card_pos.mpr (show Y.Nonempty from ⟨x,hyx⟩)
      have hk : 2 ≤ k := by unfold k; omega
      have hku : k ≤ U.card := (card_union_of_disjoint hd).symm.le.trans (card_le_card hsub)
      have hW : W.card = U.card - k := by
        unfold W k
        rw [card_sdiff_of_subset hsub,card_union_of_disjoint hd]
      have hw : W ⊆ U := sdiff_subset
      have hw' : W ⊆ T S := fun _ hi => hu (hw hi)
      have hbd : ∀ i ∈ W, ∀ j ∈ W, C.Adj i j →
          (N C W i).card + (N C W j).card ≤ k := by
        intro i hi j hj h
        exact (Nat.add_le_add (degree_mono hw i) (degree_mono hw j)).trans
          (peak i (hw hi) j (hw hj) h)
      obtain ⟨r,hr,p,hp⟩ := ih k hk hw' (by omega) hbd
      rw [hW] at hr
      have hc₁ : ∀ i ∈ X, ∀ j ∈ U, C.Adj i j → j ∈ Y ∧ (i = y ∨ j = x) := by
        intro i hi j hj h
        have hd' := swept hu hn hx hy e peak hi hj h
        refine ⟨?_,hd'⟩
        rcases hd' with rfl|rfl
        · exact mem_filter.mpr ⟨hj,h⟩
        · exact hyx
      have hc₂ : ∀ i ∈ Y, ∀ j ∈ U, C.Adj i j → j ∈ X := by
        intro i hi j hj h
        rcases swept hu hn hy hx e.symm peak.swap hi hj h with rfl|rfl
        · exact mem_filter.mpr ⟨hj,h⟩
        · exact hxy
      exact ⟨(X.card,Y.card)::r,layouts_cons hY ord hku (bound x hx y hy e) hr,
        join hxy hyx hd hsub hc₁ hc₂ hp⟩
    · obtain ⟨p,hp⟩ := numbered U
      obtain ⟨r,hr⟩ := layouts_exist (t+1) U.card cap hc
      exact ⟨r,hr,p,hp,fun i hi j hj _ h => (he ⟨i,hi,j,hj,h⟩).elim⟩

theorem labels {r : Layout} {p : V → ℕ} (hU : U.card = 13) (hp : Fits C U r p) :
    ∃ f : Fin 13 ↪ V, ∀ i j : Fin 13, i < j → C.Adj (f i) (f j) → allow r i.val j.val = true := by
  have him : U.image p = range 13 := by
    apply eq_of_subset_of_card_le
    · intro k h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_range.mpr ((hp.1.2 u hu).trans_eq hU)
    · rw [card_range,card_image_iff.mpr hp.1.1,hU]
  have pick (i : Fin 13) : ∃ v ∈ U, p v = i.val := by
    apply mem_image.mp
    rw [him]
    exact mem_range.mpr i.isLt
  choose f hf hg using pick
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    rw [← hg i,← hg j,h]
  refine ⟨⟨f,hinj⟩,?_⟩
  intro i j hij h
  have hlt : p (f i) < p (f j) := by rw [hg,hg];exact hij
  have := hp.2 _ (hf i) _ (hf j) hlt h
  rwa [hg,hg] at this

theorem labeled (ht : C.CliqueFree 3) (hn : ¬ Path C S) (hS : S.card = 10) :
    ∃ r ∈ layouts 13 13 13, ∃ f : Fin 13 ↪ V,
      ∀ i j : Fin 13, i < j → C.Adj (f i) (f j) → allow r i.val j.val = true := by
  have hT : (T S).card = 13 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),hS]
    simp [V]
  have bound : ∀ i ∈ T S, ∀ j ∈ T S, C.Adj i j →
      (N C (T S) i).card + (N C (T S) j).card ≤ 13 := by
    intro i _ j _ e
    have hd : Disjoint (N C (T S) i) (N C (T S) j) :=
      disjoint_left.mpr (fun _ h g => tri ht e (mem_filter.mp h).2 (mem_filter.mp g).2)
    rw [← card_union_of_disjoint hd,← hT]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  obtain ⟨r,hr,p,hp⟩ := decompose ht hn 13 13 (by decide) (Subset.refl _) hT.le bound
  rw [hT] at hr
  exact ⟨r,hr,labels hT hp⟩

theorem place {D : SimpleGraph (Fin 12)} (m : Fin 4) (ht : C.CliqueFree 3)
    (hn : ¬ Path C S) (hS : S.card = 10)
    (hD : ∀ i j : Fin 12, i < j → D.Adj i j → (value m.val).testBit (i.val*12+j.val) = false) :
    D ⊑ Cᶜ := by
  obtain ⟨r,hr,f,hf⟩ := labeled ht hn hS
  obtain ⟨n,h⟩ := covered hr
  have hi : Function.Injective (index n m) := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact (h m i j hij).1 he
    · exact (h m j i hji).1 he.symm
  have avoid (i j : Fin 12) (hij : i < j) (hadj : D.Adj i j) :
      ¬ C.Adj (f (index n m i)) (f (index n m j)) := by
    intro hC
    have hfalse := (h m i j hij).2 (hD i j hij hadj)
    rcases lt_or_gt_of_ne (h m i j hij).1 with hp|hp
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_left hv,max_eq_right hv,hf _ _ hp hC] at hfalse
      contradiction
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_right hv,max_eq_left hv,hf _ _ hp hC.symm] at hfalse
      contradiction
  refine ⟨⟨⟨f ∘ index n m,?_⟩,f.injective.comp hi⟩⟩
  intro i j hij
  apply (compl_adj C _ _).mpr
  refine ⟨fun h => hij.ne (hi (f.injective h)),?_⟩
  rcases lt_or_gt_of_ne hij.ne with h|h
  · exact avoid i j h hij
  · exact fun he => avoid j i h hij.symm he.symm

end DoubleStar

open ExteriorPath in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1.H2 := by
  intro m C ht _ hS
  obtain ⟨S,hcard,hind,hpair⟩ := hS
  have clean : Clean C S := by
    intro x y hx hy hne
    have he : A C S x ∩ A C S y = S.filter (fun u => C.Adj x u ∧ C.Adj y u) := by
      ext i
      simp [A]
      tauto
    rw [he]
    exact hpair x y hx hy hne
  by_cases hp : Path C S
  · obtain ⟨f,hf⟩ := build ht hcard hind clean hp
    exact realize m f hf (fun _ _ h => h.2)
  · refine DoubleStar.place m ht hp hcard ?_
    intro i j hij h
    have hz := h.2
    rw [min_eq_left hij.le,max_eq_right hij.le] at hz
    fin_cases m <;> exact hz
