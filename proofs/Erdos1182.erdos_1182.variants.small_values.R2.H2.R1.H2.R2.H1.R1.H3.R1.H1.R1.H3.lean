import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H1.R1
-- Credit: @Polymath45
-- H3 := ∀ L:List Nat,   let w := fun i:Fin 5=>(L.filter fun r=>r.testBit i.val).length   let a := L[1]?.getD 0   let b := L[2]?.getD 0   let edge := fun i j:Fin 18 =>     let x := min i.val j.val     let y := max i.val j.val     (if x<8 then if y<8 then false else       (L[x]?.getD 0).testBit ((y-8)/2) == decide (y%2=0)       else decide (x≠y ∧ (x-8)/2=(y-8)/2)) ||     decide (i≠j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val%2=0 ∧ j.val%2=0 ∧       (L.filter fun r=>r.testBit ((i.val-8)/2)).length≤3 ∧       (L.filter fun r=>r.testBit ((j.val-8)/2)).length≤3)   L.length=8 → L.Pairwise (·≤·) → L.head?=some 0 →   (∀ x∈L,x<31) →   ((∀ i,w i=if i=0 then 2 else 4) ∨ (∀ i,w i=if i=0 then 3 else 4) ∨    (∀ i,w i=if i.val<2 then 3 else 4)) →   (∀ x∈L,31-x∉L) →   (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val) →   (∀ i j:Fin 5,i≠j→ w i≤3→ w j≤3→∀ x∈L,¬(x.testBit i.val=true ∧ x.testBit j.val=true)) →   (∀ i j:Fin 5,w i≤3→ w j=4→     (∃ x∈L,x.testBit i.val=true ∧ x.testBit j.val=true) ∧     (∃ x∈L,x.testBit i.val=true ∧ x.testBit j.val=false)) →   (∀ i j:Fin 5,i<j→w i=w j→     (a.testBit j.val=true→a.testBit i.val=true) ∧     (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)) →   ∃ f:Fin 10↪Fin 18,∀ i j,i<j→     (72057645653176374:Nat).testBit (i.val*10+j.val)=false→edge (f i) (f j)=false


/-!
Use all eight independent rows, the even endpoint of pair 0, and
one endpoint of pair 2. Write S for the support of column 0 and choose
the half T of column 2 having the larger intersection with S. Since
|S| is two or three and both intersections are nonempty, |S ∖ T| = 1.
Assign S to label 5 and T to label 1. The four membership classes
now have exactly the sizes needed by the pattern below.
-/

namespace TwoSupports
open Finset

abbrev R := Fin 8
abbrev W := Fin 18
abbrev Slot := R ⊕ Bool

def rows (L : List ℕ) (i : R) : ℕ := L[i.val]?.getD 0

lemma recover {L : List ℕ} (hl : L.length = 8) : List.ofFn (rows L) = L := by
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i hi hj
    simp only [List.getElem_ofFn, rows, List.getElem?_eq_getElem hj, Option.getD_some]

def cells (r s : R → Bool) (a b : Bool) : ℕ :=
  (univ.filter fun i => r i = a ∧ s i = b).card

lemma split_left (r s : R → Bool) :
    cells r s true true + cells r s true false = (univ.filter fun i => r i = true).card := by
  simpa [cells, Finset.filter_filter] using
    card_filter_add_card_filter_not (s := univ.filter fun i => r i = true) (fun i => s i = true)

lemma split_right (r s : R → Bool) (b : Bool) :
    cells r s true b + cells r s false b = (univ.filter fun i => s i = b).card := by
  simpa [cells, Finset.filter_filter, and_comm] using
    card_filter_add_card_filter_not (s := univ.filter fun i => s i = b) (fun i => r i = true)

def pattern (k : Bool) : R → Bool × Bool :=
  ![(true,true),(false,true),(k,true),(false,false),
    (true,false),(false,true),(false,false),(false,false)]

def tint (t k : Bool) (i : R) : Bool × Bool :=
  ((pattern k i).1, if (pattern k i).2 then t else !t)

def size (k a b : Bool) : ℕ :=
  if b then
    if a then (if k then 2 else 1) else (if k then 2 else 3)
  else if a then 1 else 3

set_option maxHeartbeats 2000000 in
lemma pattern_card : ∀ t k a b : Bool,
    (univ.filter fun i => tint t k i = (a,b)).card = size k a (b == t) := by decide +kernel

lemma fit (r s : R → Bool)
    (hr : 2 ≤ (univ.filter fun i => r i = true).card ∧
      (univ.filter fun i => r i = true).card ≤ 3)
    (hs : (univ.filter fun i => s i = true).card = 4)
    (hm : ∀ b : Bool, ∃ i, r i = true ∧ s i = b) :
    ∃ t k, ∀ a b, cells r s a b = size k a (b == t) := by
  have pos (b : Bool) : 0 < cells r s true b := by
    obtain ⟨i,hi⟩ := hm b
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have h₁ := pos true
  have h₂ := pos false
  have h₃ := split_left r s
  have h₄ := split_right r s true
  have h₅ := split_right r s false
  have h₆ : (univ.filter fun i => s i = true).card +
      (univ.filter fun i => s i = false).card = 8 := by
    simpa using card_filter_add_card_filter_not (s := univ) (fun i => s i = true)
  have alt : (cells r s true true = 1 ∧ cells r s true false = 1) ∨
      (cells r s true true = 2 ∧ cells r s true false = 1) ∨
      (cells r s true true = 1 ∧ cells r s true false = 2) := by omega
  rcases alt with h | h | h
  · refine ⟨true,false,?_⟩
    intro a b
    cases a <;> cases b <;> simp [size] <;> omega
  · refine ⟨true,true,?_⟩
    intro a b
    cases a <;> cases b <;> simp [size] <;> omega
  · refine ⟨false,true,?_⟩
    intro a b
    cases a <;> cases b <;> simp [size] <;> omega

lemma permute (r s : R → Bool) (t k : Bool)
    (h : ∀ a b, cells r s a b = size k a (b == t)) :
    ∃ σ : R ≃ R, ∀ i, (r (σ i),s (σ i)) = tint t k i := by
  let c (i : R) := (r i,s i)
  have hc (x : Bool × Bool) :
      Fintype.card {i // tint t k i = x} = Fintype.card {i // c i = x} := by
    obtain ⟨a,b⟩ := x
    rw [Fintype.card_subtype, Fintype.card_subtype, pattern_card, ← h a b]
    simp only [c, cells, Prod.mk.injEq]
  let e := fun x => Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

lemma count {L : List ℕ} (hl : L.length = 8) (j : ℕ) :
    (univ.filter fun i => (rows L i).testBit j = true).card =
      (L.filter fun x => x.testBit j).length := by
  conv_rhs => rw [← recover hl]
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  rfl

def slot : Fin 10 → Slot :=
  ![.inl 0,.inr true,.inl 1,.inl 2,.inl 3,.inr false,.inl 4,.inl 5,.inl 6,.inl 7]

lemma slot_inj : ∀ i j, slot i = slot j → i = j := by decide +kernel

def model (k : Bool) : Slot → Slot → Bool
  | .inl i, .inr false | .inr false, .inl i => (pattern k i).1
  | .inl i, .inr true | .inr true, .inl i => (pattern k i).2
  | _, _ => false

lemma model_ok : ∀ (k : Bool) (i j : Fin 10), i < j →
    (72057645653176374 : ℕ).testBit (i.val * 10 + j.val) = false →
    model k (slot i) (slot j) = false := by decide +kernel

def edge (L : List ℕ) (i j : W) : Bool :=
    let x := min i.val j.val
    let y := max i.val j.val
    (if x<8 then if y<8 then false else
      (L[x]?.getD 0).testBit ((y-8)/2) == decide (y%2=0)
      else decide (x≠y ∧ (x-8)/2=(y-8)/2)) ||
    decide (i≠j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val%2=0 ∧ j.val%2=0 ∧
      (L.filter fun r=>r.testBit ((i.val-8)/2)).length≤3 ∧
      (L.filter fun r=>r.testBit ((j.val-8)/2)).length≤3)

def lift (i : R) : W := ⟨i.val, by omega⟩
def endpoint (t : Bool) : Bool → W
  | false => 8
  | true => if t then 12 else 13

def assign (σ : R ≃ R) (t : Bool) : Slot → W
  | .inl i => lift (σ i)
  | .inr b => endpoint t b

lemma high : ∀ t b : Bool, 8 ≤ (endpoint t b).val := by decide +kernel
lemma diff : ∀ t a b : Bool, endpoint t a = endpoint t b → a = b := by decide +kernel

lemma assign_inj (σ : R ≃ R) (t : Bool) : Function.Injective (assign σ t) := by
  have ne (i : R) (b : Bool) : lift i ≠ endpoint t b := by
    intro he
    have := high t b
    rw [← he] at this
    exact i.isLt.not_ge this
  rintro (i | a) (j | b) he
  · exact congrArg Sum.inl (σ.injective (Fin.ext (congrArg (fun z : W => z.val) he)))
  · exact (ne _ _ he).elim
  · exact (ne _ _ he.symm).elim
  · exact congrArg Sum.inr (diff t a b he)

lemma cross (L : List ℕ) (i : R) (t b : Bool) :
    edge L (lift i) (endpoint t b) =
      if b then ((rows L i).testBit 2 == t) else (rows L i).testBit 0 := by
  have h : (lift i).val ≤ (endpoint t b).val := i.isLt.le.trans (high t b)
  have ha : (lift i).val < 8 := i.isLt
  have hb := high t b
  simp only [edge, min_eq_left h, max_eq_right h, ha, Nat.not_lt.mpr hb, Nat.not_le.mpr ha,
    ↓reduceIte, false_and, and_false, decide_false, Bool.or_false]
  cases t <;> cases b <;> simp [endpoint,lift,rows]

lemma edge_flip (L : List ℕ) (i j : W) : edge L i j = edge L j i := by
  simp only [edge,min_comm j.val i.val,max_comm j.val i.val,ne_comm,
    and_comm,and_left_comm]

lemma matched {L : List ℕ} {t k : Bool} {σ : R ≃ R}
    (hc : ∀ i, ((rows L (σ i)).testBit 0,(rows L (σ i)).testBit 2) = tint t k i)
    (hw : (L.filter fun x => x.testBit 2).length = 4) :
    ∀ a b, edge L (assign σ t a) (assign σ t b) = model k a b := by
  have hx (i : R) (b : Bool) :
      edge L (lift (σ i)) (endpoint t b) =
        if b then (pattern k i).2 else (pattern k i).1 := by
    rw [cross]
    have h₁ : (rows L (σ i)).testBit 0 = (pattern k i).1 :=
      congrArg Prod.fst (hc i)
    have h₂ : (rows L (σ i)).testBit 2 = if (pattern k i).2 then t else !t :=
      congrArg Prod.snd (hc i)
    rw [h₁,h₂]
    cases t <;> cases b <;> cases (pattern k i).2 <;> rfl
  rintro (i | a) (j | b)
  · have h₁ : (lift (σ i)).val < 8 := (σ i).isLt
    have h₂ : (lift (σ j)).val < 8 := (σ j).isLt
    simp [edge,model,assign,h₁,h₂,Nat.not_le.mpr h₁]
  · cases b <;> exact hx i _
  · rw [edge_flip]
    cases a <;> exact hx j _
  · cases t <;> cases a <;> cases b <;> simp [edge,model,assign,endpoint,hw]

lemma embed (L : List ℕ) (hl : L.length = 8)
    (h₀ : 2 ≤ (L.filter fun x => x.testBit 0).length ∧
      (L.filter fun x => x.testBit 0).length ≤ 3)
    (h₂ : (L.filter fun x => x.testBit 2).length = 4)
    (hboth : (∃ x∈L, x.testBit 0 = true ∧ x.testBit 2 = true) ∧
      (∃ x∈L, x.testBit 0 = true ∧ x.testBit 2 = false)) :
    ∃ f : Fin 10 ↪ W, ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val * 10 + j.val) = false →
      edge L (f i) (f j) = false := by
  let r (i : R) := (rows L i).testBit 0
  let s (i : R) := (rows L i).testBit 2
  have hn (b : Bool) : ∃ i, r i = true ∧ s i = b := by
    have hx : ∃ x∈L, x.testBit 0 = true ∧ x.testBit 2 = b := by
      cases b
      · exact hboth.2
      · exact hboth.1
    obtain ⟨x,hx,h⟩ := hx
    rw [← recover hl, List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,h⟩
  obtain ⟨t,k,hfit⟩ := fit r s (by unfold r; rw [count hl]; exact h₀)
    (by unfold s; rw [count hl]; exact h₂) hn
  obtain ⟨σ,hσ⟩ := permute r s t k hfit
  let f : Fin 10 ↪ W :=
    ⟨assign σ t ∘ slot, (assign_inj σ t).comp (fun {i j} => slot_inj i j)⟩
  refine ⟨f, fun i j hij hm => ?_⟩
  change edge L (assign σ t (slot i)) (assign σ t (slot j)) = false
  rw [matched (σ := σ) (t := t) (k := k) hσ h₂]
  exact model_ok k i j hij hm

end TwoSupports

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1.H3 := by
  intro L
  dsimp only
  intro hl _ _ _ weights _ _ _ inter _
  have hlow : 2 ≤ (L.filter fun x => x.testBit 0).length ∧
      (L.filter fun x => x.testBit 0).length ≤ 3 := by
    rcases weights with h | h | h
    · rw [show (L.filter fun x => x.testBit 0).length = 2 from h 0]
      decide
    · rw [show (L.filter fun x => x.testBit 0).length = 3 from h 0]
      decide
    · rw [show (L.filter fun x => x.testBit 0).length = 3 from h 0]
      decide
  have hhigh : (L.filter fun x => x.testBit 2).length = 4 := by
    rcases weights with h | h | h <;> exact h 2
  exact TwoSupports.embed L hl hlow hhigh (inter 0 2 hlow.2 hhigh)
