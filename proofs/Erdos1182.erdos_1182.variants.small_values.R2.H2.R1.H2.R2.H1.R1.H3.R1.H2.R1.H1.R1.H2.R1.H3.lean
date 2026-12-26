import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Polymath45
-- H3 := let w (i:Fin 13):Nat:=if i.val<5 then 2 else 1   let b (x:Fin 18):Fin 13:=⟨if x.val<10 then x.val/2 else x.val-5,by split <;> omega⟩   ∀ Q:SimpleGraph (Fin 13),Maximal (fun D:SimpleGraph (Fin 13)=>D.CliqueFree 3) Q→   (∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)→   (∀ A:Finset (Fin 13),Q.IsIndepSet (A:Set (Fin 13))→(∑ i∈A,w i)≤6)→   (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6)→   ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j)


/-!
Put all the doubled vertices first. Choose labels maximizing a binary adjacency
string among the permutations that preserve weights. A branch checks one pair
and every leaf has an explicit witness. A triangle or an independent set of
weight at least seven is impossible. A neighbourhood of weight at least seven
is also impossible, since a neighbourhood is independent. Other leaves
either exhibit a larger adjacency string or give the requested embedding.

The labels in a star or gap are the hexadecimal digits of a natural number
from right to left. An embedding is stored in base eighteen. Every digit
and every relabeling are checked inside the proof. We split the tree into
subtrees to limit the cost of each kernel computation. No use of the
maximality, degree or distinct-neighbourhood assumptions is necessary.
-/

namespace FiveDoubles
open Finset SimpleGraph
open scoped Classical

abbrev W := Fin 18
variable {n : ℕ}

def w (i : Fin n) : ℕ := if i.val < 18 - n then 2 else 1
def b (hn : 10 ≤ n) (x : W) : Fin n :=
  ⟨if x.val < 2 * (18 - n) then x.val / 2 else x.val - (18 - n), by split <;> omega⟩

def required (i j : Fin 10) : Bool :=
  !(72057645653176374 : ℕ).testBit (i.val * 10 + j.val)

def Goal (hn : 10 ≤ n) (Q : SimpleGraph (Fin n)) (v : Fin n → Fin n) : Prop :=
  ∃ f : Fin 10 ↪ W, ∀ i j, i < j → required i j = true →
    ¬Q.Adj (v (b hn (f i))) (v (b hn (f j)))

set_option maxHeartbeats 1200000 in
lemma raiseLabels {Q : SimpleGraph (Fin n)} {hn : 10 ≤ n} (hhi : n ≤ 13)
    (v : Fin n ↪ Fin n) (hv : ∀ i, w (v i) = w i) (g : Goal hn Q v) : Goal hn Q id := by
  let h (i : W) := if i.val < 2 * (18 - n) then 2 * (v (b hn i)).val + i.val % 2
    else (v (b hn i)).val + (18 - n)
  have good (i : W) : h i < 18 ∧
      (if h i < 2 * (18-n) then h i / 2 else h i - (18-n)) = (v (b hn i)).val ∧
      (i.val < 2 * (18-n) → h i % 2 = i.val % 2) := by
    have e := hv (b hn i)
    unfold w at e
    have bi : (b hn i).val = if i.val < 2 * (18-n) then i.val / 2 else i.val - (18-n) := rfl
    dsimp only [h]
    split_ifs at * <;> omega
  let r (i : W) : W := ⟨h i, (good i).1⟩
  have hr (i : W) : b hn (r i) = v (b hn i) := Fin.ext (good i).2.1
  have hinj : Function.Injective r := by
    intro i j hij
    have he := v.injective ((hr i).symm.trans ((congrArg (b hn) hij).trans (hr j)))
    have hv' : h i = h j := congrArg Fin.val hij
    have hi := (good i).2.2
    have hj := (good j).2.2
    have hvb := congrArg Fin.val he
    dsimp only [b] at hvb
    apply Fin.ext
    split_ifs at hvb <;> omega
  obtain ⟨f,hf⟩ := g
  refine ⟨f.trans ⟨r,hinj⟩, fun i j hij ht => ?_⟩
  change ¬Q.Adj (b hn (r (f i))) (b hn (r (f j)))
  rw [hr,hr]
  exact hf i j hij ht

def index (a b : (Fin n)) : ℕ := 13 * a.val + b.val

def addPair (s : ℕ) (a b : (Fin n)) := (s ||| 2 ^ index a b) ||| 2 ^ index b a

def supports (s : ℕ) (R : (Fin n) → (Fin n) → Prop) : Prop :=
  ∀ i j, s.testBit (index i j) = true → R i j

lemma extend (hhi : n ≤ 13) {s : ℕ} {R : (Fin n) → (Fin n) → Prop} (h : supports s R) {a b : (Fin n)}
    (hab : R a b) (hba : R b a) : supports (addPair s a b) R := by
  have key (i j u v : (Fin n)) (he : index i j = index u v) : i = u ∧ j = v := by
    unfold index at he
    have h₁ : i.val = u.val := by omega
    have h₂ : j.val = v.val := by omega
    exact ⟨Fin.ext h₁, Fin.ext h₂⟩
  intro i j hij
  simp only [addPair, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at hij
  rcases hij with (hij | hij) | hij
  · exact h i j hij
  · obtain ⟨rfl,rfl⟩ := key i j a b hij.symm
    exact hab
  · obtain ⟨rfl,rfl⟩ := key i j b a hij.symm
    exact hba

abbrev Pair (n : ℕ) := (Fin n) × (Fin n)
noncomputable def score (Q : SimpleGraph (Fin n)) (v : (Fin n) → (Fin n)) : List (Pair n) → ℕ
  | [] => 0
  | (i,j) :: l => (if Q.Adj (v i) (v j) then 2 ^ l.length else 0) + score Q v l

lemma score_lt (Q : SimpleGraph (Fin n)) (v : (Fin n) → (Fin n)) (l : List (Pair n)) :
    score Q v l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons e l ih =>
    rcases e with ⟨i,j⟩
    rw [score, List.length_cons, pow_succ]
    split <;> omega

def improves (s t : ℕ) (p : (Fin n) → (Fin n)) : List (Pair n) → Bool
  | [] => false
  | (i,j) :: l =>
    let add := s.testBit (index (p i) (p j))
    let del := t.testBit (index i j)
    (add && del) || ((add || del || decide ((p i = i ∧ p j = j) ∨ (p i = j ∧ p j = i))) && improves s t p l)

lemma improves_sound {Q : SimpleGraph (Fin n)} {v : (Fin n) → (Fin n)} {s t : ℕ}
    (hs : supports s fun i j => Q.Adj (v i) (v j))
    (hn : supports t fun i j => ¬Q.Adj (v i) (v j))
    (p : (Fin n) → (Fin n)) (l : List (Pair n)) (h : improves s t p l = true) :
    score Q v l < score Q (v ∘ p) l := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rcases e with ⟨i,j⟩
    simp only [improves, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [score, Function.comp_apply]
    rcases h with ⟨ha,hd⟩ | ⟨(ha | hd) | (⟨hi,hj⟩ | ⟨hi,hj⟩),hr⟩
    · rw [if_pos (hs _ _ ha), if_neg (hn _ _ hd)]
      have := score_lt Q v l
      omega
    · have := ih hr
      have hpow := Nat.zero_le (2 ^ l.length)
      rw [if_pos (hs _ _ ha)]
      split <;> omega
    · have := ih hr
      have hpow := Nat.zero_le (2 ^ l.length)
      rw [if_neg (hn _ _ hd)]
      split <;> omega

    · simp only [hi,hj]
      exact Nat.add_lt_add_left (ih hr) _
    · simp only [hi,hj,Q.adj_comm (v j) (v i)]
      exact Nat.add_lt_add_left (ih hr) _

def Best (order : List (Pair n)) (Q : SimpleGraph (Fin n)) (v : (Fin n) ↪ (Fin n)) :=
  ∀ f : (Fin n) ↪ (Fin n), (∀ i, w (f i) = w i) → score Q f order ≤ score Q v order

lemma choose (order : List (Pair n)) (Q : SimpleGraph (Fin n)) : ∃ v : (Fin n) ↪ (Fin n), (∀ i, w (v i) = w i) ∧ Best order Q v := by
  let U := univ.filter (fun v : (Fin n) ↪ (Fin n) => ∀ i, w (v i) = w i)
  have hu : U.Nonempty :=
    ⟨Function.Embedding.refl (Fin n), mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image U (fun v => score Q v order) hu
  exact ⟨v,(mem_filter.mp hv).2, fun f hf => hm f (mem_filter.mpr ⟨mem_univ _, hf⟩)⟩

lemma inj {n : ℕ} {α : Type} (p : Fin n → α)
    (h : ∀ i j, i < j → p i ≠ p j) : Function.Injective p := by
  intro i j he
  rcases lt_trichotomy i j with hlt | eq | hgt
  · exact ((h i j hlt) he).elim
  · exact eq
  · exact ((h j i hgt) he.symm).elim

lemma heavy {Q : SimpleGraph (Fin n)} (hi : ∀ A : Finset (Fin n),
    Q.IsIndepSet (A : Set (Fin n)) → (∑ i ∈ A, w i) ≤ 6)
    {k : ℕ} (p : Fin k ↪ Fin n) (hw : 7 ≤ ∑ i, w (p i))
    (hn : ∀ i j, i ≠ j → ¬Q.Adj (p i) (p j)) : False := by
  have h := hi (univ.map p) (by
    intro x hx y hy hne
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := mem_map.mp hy
    exact hn i j (fun eq => hne (by rw [eq])))
  rw [sum_map] at h
  exact (Nat.not_le_of_gt hw) h

-- The hexadecimal digits encode a permutation and its inverse.
def digits (hn : 10 ≤ n) (m : ℕ) (i : Fin n) : Fin n :=
  ⟨m / 16 ^ i.val % 16 % n, Nat.mod_lt _ (by omega)⟩

def absent (t : ℕ) (i j : Fin n) := i = j ∨ t.testBit (index i j) = true
instance (t : ℕ) (i j : Fin n) : Decidable (absent t i j) := by unfold absent; infer_instance

def unpack (hn : 10 ≤ n) (k m : ℕ) (i : Fin k) : Fin n :=
  ⟨m / 16 ^ i.val % 16 % n, Nat.mod_lt _ (by omega)⟩

def path (m : ℕ) (i : Fin 10) : W := ⟨m / 18 ^ i.val % 18, Nat.mod_lt _ (by decide)⟩

inductive Tree (n : ℕ) where
  | B (a b : Fin n) (yes no : Tree n)
  | T (a b c : Fin n)
  | G (k u : ℕ)
  | S (a : Fin n) (k u : ℕ)
  | P (m r : ℕ)
  | H (u : ℕ)

def check (hn : 10 ≤ n) (order : List (Pair n)) (s t : ℕ) : Tree n → Bool
  | .B i j l r => check hn order (addPair s i j) t l && check hn order s (addPair t i j) r
  | .T i j k => s.testBit (index i j) && s.testBit (index i k) && s.testBit (index j k)
  | .G k u =>
    let p := unpack hn k u
    decide ((7 ≤ ∑ i, w (p i)) ∧
      ∀ i j, i ≠ j → p i ≠ p j ∧ t.testBit (index (p i) (p j)) = true)
  | .S a k u =>
    let p := unpack hn k u
    decide ((7 ≤ ∑ i, w (p i)) ∧ (∀ i, s.testBit (index a (p i)) = true) ∧
      ∀ i j, i < j → p i ≠ p j)
  | .P m r => decide (∀ i, digits hn r (digits hn m i) = i ∧ w (digits hn m i) = w i) &&
      improves s t (digits hn m) order
  | .H u =>
    let p := path u
    decide (∀ i j, i < j → p i ≠ p j ∧
      (required i j = true → absent t (b hn (p i)) (b hn (p j))))

set_option maxHeartbeats 1600000 in
lemma sound {Q : SimpleGraph (Fin n)} {hl : 10 ≤ n} (hu : n ≤ 13) (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset (Fin n), Q.IsIndepSet (A : Set (Fin n)) → (∑ i ∈ A, w i) ≤ 6)
    (order : List (Pair n)) (v : Fin n ↪ Fin n) (hv : ∀ i, w (v i) = w i) (hm : Best order Q v)
    (c : Tree n) (s t : ℕ)
    (hs : supports s fun i j => Q.Adj (v i) (v j))
    (hn : supports t fun i j => ¬ Q.Adj (v i) (v j))
    (hc : check hl order s t c = true) : Goal hl Q v := by
  induction c generalizing s t with
  | B i j l r il ir =>
    obtain ⟨hl',hr⟩ := Bool.and_eq_true_iff.mp
      (show (check hl order (addPair s i j) t l && check hl order s (addPair t i j) r) = true from hc)
    by_cases h : Q.Adj (v i) (v j)
    · exact il _ _ (extend hu hs (a := i) (b := j) h h.symm) hn hl'
    · exact ir _ _ hs (extend hu hn (a := i) (b := j) h (fun e => h e.symm)) hr
  | T i j k =>
    simp only [check, Bool.and_eq_true_iff] at hc
    exact False.elim (ht _ (is3Clique_triple_iff.mpr
      ⟨hs i j hc.1.1, hs i k hc.1.2, hs j k hc.2⟩))
  | G k code =>
    let p := unpack hl k code
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin k ↪ Fin n := ⟨p, inj p fun i j h => (hc.2 i j h.ne).1⟩
    refine False.elim (heavy hi (u.trans v) ?_ (fun i j h => hn _ _ (hc.2 i j h).2))
    change 7 ≤ ∑ i, w (v (p i))
    simpa only [hv] using hc.1
  | S a k code =>
    let p := unpack hl k code
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin k ↪ Fin n := ⟨p, inj p hc.2.2⟩
    refine False.elim (heavy hi (u.trans v) ?_
      (fun i j _ h => ht _ (is3Clique_triple_iff.mpr
        ⟨hs a (p i) (hc.2.1 i), hs a (p j) (hc.2.1 j), h⟩)))
    change 7 ≤ ∑ i, w (v (p i))
    simpa only [hv] using hc.1
  | P m r =>
    simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    let u : Fin n ↪ Fin n := ⟨digits hl m, Function.LeftInverse.injective
      (show Function.LeftInverse (digits hl r) (digits hl m) from fun i => (hc.1 i).1)⟩
    exact False.elim (not_lt_of_ge (hm (u.trans v) (fun i => (hv _).trans (hc.1 i).2))
      (improves_sound hs hn (digits hl m) order hc.2))
  | H code =>
    let p := path code
    simp only [check, decide_eq_true_eq] at hc
    refine ⟨⟨p, inj p fun i j h => (hc i j h).1⟩, ?_⟩
    intro i j hij h
    change ¬ Q.Adj (v (b hl (p i))) (v (b hl (p j)))
    rcases (hc i j hij).2 h with he | he
    · rw [he]
      exact Q.loopless.irrefl _
    · exact hn _ _ he

lemma solution {Q : SimpleGraph (Fin n)} {hl : 10 ≤ n} (hu : n ≤ 13) (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset (Fin n), Q.IsIndepSet (A : Set (Fin n)) → (∑ i ∈ A, w i) ≤ 6)
    (order : List (Pair n)) (c : Tree n) (hc : check hl order 0 0 c = true) : Goal hl Q id := by
  obtain ⟨v,hv,hm⟩ := choose order Q
  exact raiseLabels hu v hv (sound hu ht hi order v hv hm _ _ _ (by simp [supports]) (by simp [supports]) hc)

def order13 : List (Pair 13) := [
  (0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),
  (2,4),(3,4),(1,5),(2,5),(4,5),(3,5),(0,5),(1,6),
  (2,6),(4,6),(3,6),(0,6),(1,7),(2,7),(4,7),(3,7),
  (0,7),(1,8),(2,8),(4,8),(3,8),(0,8),(1,9),(2,9),
  (4,9),(3,9),(0,9),(1,10),(2,10),(4,10),(3,10),(0,10),
  (1,11),(2,11),(4,11),(3,11),(0,11),(1,12),(2,12),(4,12),
  (3,12),(0,12),(5,6),(5,7),(6,7),(5,8),(6,8),(7,8),
  (5,9),(6,9),(7,9),(8,9),(5,10),(6,10),(7,10),(8,10),
  (9,10),(5,11),(6,11),(7,11),(8,11),(9,11),(10,11),(5,12),
  (6,12),(7,12),(8,12),(9,12),(10,12),(11,12)]

def Valid (s t : ℕ) : Prop := ∃ c : Tree 13, check (by decide) order13 s t c = true

lemma joinCase {s t : ℕ} (i j : Fin 13)
    (l : Valid (addPair s i j) t) (r : Valid s (addPair t i j)) : Valid s t := by
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := r
  exact ⟨.B i j a b, Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩

set_option maxHeartbeats 2000000 in
def tree1 : Tree 13 :=
 (.S 0 4 0x4321)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case1 : Valid 0x1000800400201e 0x0 := ⟨tree1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree2 : Tree 13 :=
 (.T 0 1 2)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case2 : Valid 0x800c00a00e 0x10000000000010 := ⟨tree2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree3 : Tree 13 :=
 (.T 0 1 3)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case3 : Valid 0x1800401200e 0x10000008008010 := ⟨tree3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree4 : Tree 13 :=
 (.T 0 2 3)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case4 : Valid 0x2002802402200e 0x10010008018010 := ⟨tree4, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree5 : Tree 13 :=
 (.B 1 5 (.B 2 5 (.B 1 6 (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.S 2 5 0x87540) (.B 3 8 (.B 1 9 (.S 1
 5 0x96540) (.B 2 9 (.S 2 5 0x97540) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 5 0xa7540) (.B 3 10 (.S 3 5 0xa9840) (.G 4 0xa321))))
 (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.S
 1 5 0x96540) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.S 3 5 0x98740) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321))))
 (.B 2 6 (.P 0xcba9876543120 0xcba9876543120) (.B 3 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543120 0xcba9867543120)
 (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543120 0xcba9687543120) (.B 3 8 (.S 3 5 0x87640) (.G 4
 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321)))) (.B 4 5 (.T 1 4 5) (.B 3 5 (.P 0xcba9876542310 0xcba9876542310) (.B 0 5 (.T 0 1 5) (.B
 1 6 (.B 2 6 (.P 0xcba9875643210 0xcba9875643210) (.B 3 6 (.P 0xcba9875642310 0xcba9875642310) (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B
 4 7 (.T 2 4 7) (.B 3 7 (.P 0xcba9865741320 0xcba9857642130) (.B 0 7 (.T 0 2 7) (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.B 1 9 (.S 1 5 0x96540)
 (.B 2 9 (.S 2 5 0x98740) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 5 0xa8740) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11
 (.S 2 5 0xb8740) (.B 3 11 (.S 3 5 0xba940) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B
 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba7986542310 0xcba8796542310) (.G 4 0x9321)))) (.G 4 0x8321))))))) (.B 3
 7 (.P 0xcba9876542310 0xcba9876542310) (.G 4 0x7321)))))) (.B 2 6 (.B 1 7 (.P 0xcba9867542310 0xcba9867542310) (.B 2 7 (.P 0xcba9857641320
 0xcba9865742130) (.B 3 7 (.B 1 8 (.P 0xcba9768542310 0xcba9687542310) (.B 2 8 (.P 0xcba9758641320 0xcba9685742130) (.B 3 8 (.P 0xcba9658741230
 0xcba9658741230) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 3 6 (.P 0xcba9876542310 0xcba9876542310) (.G 4 0x6321)))))))) (.B 2 5 (.P
 0xcba9876541320 0xcba9876542130) (.B 3 5 (.P 0xcba9876541230 0xcba9876541230) (.G 4 0x5321))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case5 : Valid 0xe008804402200e 0x10030028018010 := ⟨tree5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree6 : Tree 13 :=
 (.B 1 6 (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.S 2 5 0x87540) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2
 9 (.S 2 5 0x97540) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 5 0xa7540) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2
 5 0xb7540) (.B 3 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 5 0xc7540) (.B 3 12 (.S 3 6 0xcba980) (.G 4 0xc321)))) (.G 4 0xb321))))
 (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9870) (.G
 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 2 6 (.P 0xcba9876543120 0xcba9876543120) (.B
 3 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543120 0xcba9867543120) (.B 3 7 (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768543120 0xcba9687543120) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543120
 0xcba6987543120) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a543120 0xcb6a987543120) (.B 3 10 (.S
 3 6 0xa98760) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case6 : Valid 0xc00600080c406200e 0x900b0028018010 := ⟨tree6, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree7 : Tree 13 :=
 (.T 1 4 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case7 : Valid 0x24026000804406200e 0x800900b00a8018010 := ⟨tree7, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree8 : Tree 13 :=
 (.B 1 6 (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.S 2 5 0x98740) (.B 3
 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 5 0xa8740) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2 5 0xb8740) (.B 3 11 (.B 1
 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 5 0xc8740) (.B 3 12 (.S 3 6 0xcba950) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4
 0x9321)))) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2
 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11
 (.S 3 6 0xba9850) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.S
 1 5 0xa6540) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98750) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321))))
 (.G 4 0x7321)))) (.B 2 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2
 8 (.S 2 5 0x87640) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 5 0x97640) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.S 2 5 0xa7640) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 5 0xb7640) (.B 3
 11 (.S 3 6 0xba9850) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98750) (.G
 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 3 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P
 0xcba9867543210 0xcba9867543210) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.S 3 6 0x987650) (.G 4
 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case8 : Valid 0x14006010804406200e 0x2802900b00a8018010 := ⟨tree8, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree9 : Tree 13 :=
 (.B 0 5 (.T 0 1 5) (.B 1 6 (.B 2 6 (.P 0xcba9875643210 0xcba9875643210) (.B 4 6 (.T 1 4 6) (.B 3 6 (.P 0xcba9875643210 0xcba9875643210)
 (.B 0 6 (.T 0 1 6) (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B 4 7 (.T 2 4 7) (.B 3 7 (.P 0xcba9865743120 0xcba9857643120) (.B 0 7 (.T 0
 2 7) (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.B 4 8 (.T 2 4 8) (.B 3 8 (.P 0xcba9765843120 0xcba9587643120) (.B 0 8 (.T 0 2 8) (.B 1 9
 (.S 1 5 0x96540) (.B 2 9 (.S 2 5 0x98740) (.B 4 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 5 0xa8740) (.B 4 10 (.B 1 11 (.S 1 5 0xb6540)
 (.B 2 11 (.S 2 5 0xb8740) (.B 4 11 (.S 4 5 0xba921) (.B 3 11 (.B 0 11 (.T 0 3 11) (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 5 0xc8740)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 2 7 8) (.B 5 11 (.B 7 11 (.T 5 7 11) (.B 8 11 (.T 5 8 11) (.G 5 0xb8740)))
 (.B 6 11 (.B 7 11 (.T 6 7 11) (.B 8 11 (.T 6 8 11) (.G 5 0xb8740))) (.G 5 0xb6540)))) (.B 7 8 (.T 2 7 8) (.H 1880176324330))) (.B
 6 8 (.P 0xcba9568743120 0xcba9657843120) (.G 5 0x86540))) (.B 5 8 (.P 0xcba9657843120 0xcba9568743120) (.H 1461149010328))) (.B 6
 7 (.P 0xcba9568743120 0xcba9657843120) (.G 5 0x76540))))))) (.G 4 0xb321))))) (.B 3 10 (.B 0 10 (.T 0 3 10) (.B 1 11 (.S 1 5 0xb6540)
 (.B 2 11 (.S 2 5 0xb8740) (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 5 0xc8740) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8
 (.B 7 8 (.T 2 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 5 8 10) (.G 5 0xa8740))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T
 6 8 10) (.G 5 0xa8740))) (.G 5 0xa6540)))) (.B 7 8 (.T 2 7 8) (.H 1880176324330))) (.B 6 8 (.P 0xcba9568743120 0xcba9657843120) (.G
 5 0x86540))) (.B 5 8 (.P 0xcba9658743120 0xcba9658743120) (.H 1461149010328))) (.B 6 7 (.P 0xcba9568743120 0xcba9657843120) (.G 5
 0x76540))))))))) (.G 4 0xa321))))) (.B 3 9 (.B 0 9 (.T 0 3 9) (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 5 0xa8740) (.B 1 11 (.S 1
 5 0xb6540) (.B 2 11 (.S 2 5 0xb8740) (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 5 0xc8740) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5
 8 (.B 6 8 (.B 7 8 (.T 2 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98740))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x96540)))) (.B 7 8 (.T 2 7 8) (.H 1880176324330))) (.B 6 8 (.P 0xcba9568743120 0xcba9657843120) (.G 5 0x86540))) (.B 5 8 (.P
 0xcba9657843120 0xcba9568743120) (.H 1461149010328))) (.B 6 7 (.P 0xcba9568743120 0xcba9657843120) (.G 5 0x76540))))))))))) (.G 4
 0x9321)))))))) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B
 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3
 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 3 12 (.S 3 6 0xcba980) (.G 4 0xc321)))) (.G 4 0xb321))))
 (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321))))))) (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9870) (.G
 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))))))) (.B 2 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 2 7 (.P 0xcba9857643120 0xcba9865743120) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9758643120 0xcba9685743120)
 (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759643120 0xcba6985743120) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb9875a643120 0xcb6a985743120) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P
 0xca9875b643120 0xc6ba985743120) (.B 3 11 (.S 3 6 0xba9870) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G
 4 0x7321)))) (.B 3 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.B 1 8 (.P
 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 3 10 (.S 3 6 0xa98760) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case9 : Valid 0x4006000804406200e 0x3802901b00a8018010 := ⟨tree9, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree10 : Tree 13 :=
 (.B 2 5 (.P 0xcba9876543120 0xcba9876543120) (.B 3 5 (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875643120 0xcba9875643120)
 (.B 3 6 (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P 0xcba9865743120 0xcba9857643120) (.B 3 7 (.B 1 8 (.P 0xcba9765843210
 0xcba9587643210) (.B 2 8 (.P 0xcba9765843120 0xcba9587643120) (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8765943120
 0xcba5987643120) (.B 3 9 (.S 3 6 0x987650) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321)))) (.G 4 0x5321)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case10 : Valid 0x6000804402200e 0x400900b0028058010 := ⟨tree10, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree11 : Tree 13 :=
 (.P 0xcba9876542310 0xcba9876542310)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case11 : Valid 0xa008800402200e 0x50030068018010 := ⟨tree11, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree12 : Tree 13 :=
 (.T 1 4 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case12 : Valid 0x2c022000808406200e 0xd00b0068018010 := ⟨tree12, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree13 : Tree 13 :=
 (.B 1 6 (.B 2 6 (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.S 2 6 0x987650)
 (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2 6 0xb87650) (.B 3
 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 6 0xc87650) (.B 3 12 (.S 3 6 0xcba950) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321))))
 (.G 4 0x9321)))) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540)
 (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B
 3 11 (.S 3 6 0xba9850) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2
 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B
 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98750) (.G 4 0xa321)))) (.G 4 0x9321))))
 (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 4 6 (.T 1 4 6) (.B 3 6 (.P 0xcba9876542310 0xcba9876542310) (.G 4 0x6432)))) (.B 2 6 (.B 1
 7 (.P 0xcba9867542310 0xcba9867542310) (.B 2 7 (.B 1 8 (.P 0xcba9768542310 0xcba9687542310) (.B 2 8 (.B 1 9 (.P 0xcba8769542310 0xcba6987542310)
 (.B 2 9 (.S 2 6 0x987650) (.B 3 9 (.B 1 10 (.P 0xcb9876a542310 0xcb6a987542310) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P
 0xca9876b542310 0xc6ba987542310) (.B 2 11 (.S 2 6 0xb87650) (.B 3 11 (.B 1 12 (.P 0xba9876c542310 0x6cba987542310) (.B 2 12 (.S 2
 6 0xc87650) (.B 3 12 (.S 3 6 0xcba950) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 3 8 (.B 1 9 (.P 0xcba8769542310
 0xcba6987542310) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a542310 0xcb6a987542310) (.B 2 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.P 0xca9876b542310 0xc6ba987542310) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 3 11 (.S 3 6 0xba9850) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.P 0xcba9768542310
 0xcba9687542310) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769542310 0xcba6987542310) (.B 2 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a542310 0xcb6a987542310) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S
 3 6 0xa98750) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 3 6 (.P 0xcba9876542310 0xcba9876542310) (.G
 4 0x6321))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case13 : Valid 0x1c002010808406200e 0x2002d00b0068018010 := ⟨tree13, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree14 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case14 : Valid 0xe002000808406202e 0x3002d01b0068018010 := ⟨tree14, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree15 : Tree 13 :=
 (.B 2 6 (.B 1 7 (.S 1 5 0x76540) (.B 2 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.S 2 6 0x987650) (.B
 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2 6 0xb87650) (.B 3 11 (.B
 9 10 (.T 3 9 10) (.B 9 11 (.T 3 9 11) (.B 10 11 (.T 3 10 11) (.G 5 0xba921)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321))))
 (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.B 1 12 (.S 1 5 0xc6540)
 (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 3 12 (.S 3 6 0xcba980) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4
 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.S 1 5
 0x96540) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9870) (.G 4 0xb321)))) (.G
 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 4 6 (.T 1 4 6) (.B 3 6 (.B 0 6 (.T 0 1 6) (.B 1 7 (.S 1 5 0x76540)
 (.B 2 7 (.B 3 7 (.B 1 8 (.S 1 5 0x86540) (.B 2 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 6 0xa98750)
 (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2 6 0xb98750) (.B 3 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 6 0xc98750) (.B 3
 12 (.S 3 6 0xcba760) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.S 3 6 0xba9760) (.G
 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 3 8 (.P 0xcba9875642310 0xcba9875642310) (.G 4 0x8321)))) (.B 1 8 (.S 1 5 0x86540)
 (.B 2 8 (.B 4 8 (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.B 4 9 (.B 3 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 7 8 (.T 2 7 8) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.G 5 0x98731))))) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B
 2 10 (.S 2 6 0xa98750) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2 6 0xb98750) (.B 3 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12
 (.S 2 6 0xc98750) (.B 3 12 (.S 3 6 0xcba960) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.B 5 7 (.T 2 5 7) (.B 5 8 (.T 2
 5 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 2 5 9) (.B 7 9 (.T 2 7 9) (.H 1463552980514)))))))) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10
 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.B
 1 12 (.S 1 5 0xc6540) (.B 2 12 (.P 0xba9c876543210 0x9cba876543210) (.B 3 12 (.S 3 6 0xcba960) (.G 4 0xc321)))) (.G 4 0xb321))))
 (.G 4 0xa321)))) (.G 4 0x9321))))) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.S 2 6 0xa98750)
 (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.S 2 6 0xb98750) (.B 3 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.S 2 6 0xc98750) (.B 3
 12 (.S 3 6 0xcba860) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.S 3 6 0xba9860) (.G
 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B
 5 7 (.T 2 5 7) (.B 5 8 (.T 2 5 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 2 5 9) (.B 7 9 (.T 2 7 9) (.H 1462940760500))))))) (.B 3 9 (.B 1
 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 3 11 (.B 1 12 (.S 1 5 0xc6540) (.B 2 12 (.P 0xba9c876543210 0x9cba876543210) (.B 3 12 (.S 3 6 0xcba960) (.G
 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))))) (.B 3 8 (.B 1 9 (.S 1 5 0x96540) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 3 9 (.B 1 10 (.S 1 5 0xa6540) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6540) (.B 2 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9860) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321))))) (.B 3 7 (.P 0xcba9875642310
 0xcba9875642310) (.G 4 0x7321))))) (.G 4 0x6432))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case15 : Valid 0x800c00200080840e200e 0x3202d01b0068018030 := ⟨tree15, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree16 : Tree 13 :=
 (.B 2 6 (.B 3 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 1 9
 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 6 0x987650) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S
 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 3 11 (.B 1 12 (.P 0xba9876c543210
 0x6cba987543210) (.B 2 12 (.S 2 6 0xc87650) (.B 3 12 (.S 3 6 0xcba960) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321))))
 (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P
 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9860) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B
 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98760) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B
 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 4 7 (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.B 4 8 (.B 3 8 (.P 0xcba9768543210 0xcba9687543210) (.B 6 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2
 7 8) (.G 5 0x87631))))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 6 0x987650) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B
 3 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.S 2 6 0xc87650) (.B 3 12 (.S 3 6 0xcba980) (.G 4 0xc321)))) (.G 4 0xb321))))
 (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8)
 (.H 1462940655488)))))))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3
 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P
 0xba98c76543210 0x8cba976543210) (.B 3 12 (.S 3 6 0xcba980) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G
 4 0x8321))))) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S
 2 6 0x987650) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 3 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.S 2 6 0xc87650) (.B
 3 12 (.S 3 6 0xcba970) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9870) (.G
 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 3 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.H
 1462328435474))))))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B
 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba98c76543210
 0x8cba976543210) (.B 3 12 (.S 3 6 0xcba980) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321))))))
 (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 3 11 (.S 3 6 0xba9870) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321))))) (.B 3 6 (.B 1 7
 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 3 10 (.S 3 6 0xa98760) (.G
 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case16 : Valid 0xc002000808406200e 0x803202d01b0068098030 := ⟨tree16, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree17 : Tree 13 :=
 (.B 4 5 (.T 1 4 5) (.B 3 5 (.P 0xcba9876542310 0xcba9876542310) (.G 4 0x5432)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case17 : Valid 0x4002000800406200e 0x800d00b00e8018010 := ⟨tree17, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree18 : Tree 13 :=
 (.B 2 5 (.B 3 5 (.B 1 6 (.P 0xcba9875642310 0xcba9875642310) (.B 2 6 (.B 1 7 (.P 0xcba9865742310 0xcba9857642310) (.B 2 7 (.B 1 8
 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 3 9 (.B 1
 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11
 (.S 2 6 0xb87650) (.B 3 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.S 2 6 0xc87650) (.B 3 12 (.S 3 6 0xcba950) (.G
 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9850) (.G
 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 3 7 (.B 1 8 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98750) (.G
 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B 3 6 (.P 0xcba9876542310 0xcba9876542310) (.G 4 0x6321)))) (.B
 1 6 (.P 0xcba9875642310 0xcba9875642310) (.B 2 6 (.B 4 6 (.B 3 6 (.P 0xcba9875643210 0xcba9875643210) (.B 1 7 (.P 0xcba9865742310
 0xcba9857642310) (.B 2 7 (.B 3 7 (.B 1 8 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210)
 (.B 2 9 (.S 2 6 0x987650) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P
 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.S 2 6 0xb87650) (.B 3 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.S 2
 6 0xc87650) (.B 3 12 (.S 3 6 0xcba970) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.B 3 8 (.B 1 9 (.P 0xcba8765943210
 0xcba5987643210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 3 11 (.S 3 6 0xba9870) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5
 7) (.B 6 7 (.T 2 6 7) (.G 5 0x76531))))) (.B 3 7 (.B 1 8 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210
 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9870) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G
 4 0x7321))))) (.B 3 6 (.B 1 7 (.P 0xcba9865742310 0xcba9857642310) (.B 2 7 (.B 1 8 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.B
 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10
 (.S 2 6 0xa87650) (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.S 2 6 0xb87650) (.B 3 11 (.B 1 12 (.P 0xba98765c43210
 0x5cba987643210) (.B 2 12 (.S 2 6 0xc87650) (.B 3 12 (.S 3 6 0xcba960) (.G 4 0xc321)))) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321))))
 (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210
 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P
 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9860) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.B
 3 7 (.B 1 8 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8765943210
 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98760) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.B
 1 7 (.P 0xcba9865742310 0xcba9857642310) (.B 2 7 (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5
 7) (.B 6 7 (.T 2 6 7) (.G 5 0x76531))))) (.B 3 7 (.B 1 8 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210
 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9870) (.G 4 0xb321)))) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G
 4 0x7321)))))) (.B 3 6 (.B 1 7 (.P 0xcba9865742310 0xcba9857642310) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.B 1 8
 (.P 0xcba9765842310 0xcba9587642310) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210)
 (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 3 10 (.S 3 6 0xa98760) (.G 4 0xa321)))) (.G 4 0x9321)))) (.G 4 0x8321)))) (.G 4 0x7321)))) (.G 4 0x6321))))) (.B 3 5 (.P 0xcba9876542310
 0xcba9876542310) (.G 4 0x5321)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case18 : Valid 0x2000800402200e 0x400d00b0068058010 := ⟨tree18, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree19 : Tree 13 :=
 (.B 2 3 (.T 0 2 3) (.B 2 4 (.P 0xcba9876543120 0xcba9876543120) (.B 3 4 (.P 0xcba9876542130 0xcba9876541320) (.G 4 0x4321))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case19 : Valid 0x800400200e 0x30010008038010 := ⟨tree19, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree20 : Tree 13 :=
 (.P 0xcba9876534210 0xcba9876534210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case20 : Valid 0x10000004002016 0x8000000008 := ⟨tree20, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree21 : Tree 13 :=
 (.T 0 1 2)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case21 : Valid 0xc00a006 0x10008000000018 := ⟨tree21, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree22 : Tree 13 :=
 (.P 0xcba9876524301 0xcba9876532401)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case22 : Valid 0x20010004032006 0x10008008008018 := ⟨tree22, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree23 : Tree 13 :=
 (.B 2 4 (.P 0xcba9876514302 0xcba9876532041) (.B 3 4 (.P 0xcba9876504213 0xcba9876530214) (.B 1 5 (.B 2 5 (.B 4 5 (.B 3 5 (.T 1 3
 5) (.B 0 5 (.T 0 1 5) (.B 1 6 (.B 4 6 (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.B 1 7 (.S 1 5 0x76530) (.B 2 7 (.B 4 7 (.B 1 8 (.S
 1 5 0x86530) (.B 2 8 (.S 2 5 0x87530) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97530) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.S 2 5 0xa7530) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb7530) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 3 7 (.T 2 3 7) (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.S 1 5
 0x86530) (.B 2 8 (.P 0xcba9786540213 0xcba9786540213) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796540213 0xcba7986540213)
 (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6540213 0xcb7a986540213) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6540213
 0xc7ba986540213) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421))))))
 (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.G 4 0x6430)))) (.B 2 6 (.P 0xcba9876540123 0xcba9876540123) (.B 4 6 (.B 1 7 (.P 0xcba9867540213
 0xcba9867540213) (.B 2 7 (.P 0xcba9867540123 0xcba9867540123) (.B 4 7 (.B 1 8 (.P 0xcba9768540213 0xcba9687540213) (.B 2 8 (.P 0xcba9768540123
 0xcba9687540123) (.B 4 8 (.B 1 9 (.P 0xcba8769540213 0xcba6987540213) (.B 2 9 (.P 0xcba8769540123 0xcba6987540123) (.B 4 9 (.B 1
 10 (.P 0xcb9876a540213 0xcb6a987540213) (.B 2 10 (.P 0xcb9876a540123 0xcb6a987540123) (.B 4 10 (.B 1 11 (.P 0xca9876b540213 0xc6ba987540213)
 (.B 2 11 (.P 0xca9876b540123 0xc6ba987540123) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))))) (.B 3 5 (.T 1 3 5) (.B 0 5 (.T 0 1 5) (.G 4 0x5430)))) (.B 4 5 (.B 3 5 (.T 1 3 5)
 (.B 0 5 (.T 0 1 5) (.B 1 6 (.B 4 6 (.B 1 7 (.S 1 5 0x76530) (.B 2 7 (.B 4 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.B 4 8 (.B 1 9 (.S
 1 5 0x96530) (.B 2 9 (.S 2 5 0x98730) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa8730) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530)
 (.B 2 11 (.S 2 5 0xb8730) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.T 2 3 8) (.B 0
 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.S
 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 3 7 (.T 2 3 7) (.B 0 7 (.T 0
 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.S 1 5 0x96530)
 (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B
 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421))))
 (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.G 4 0x6430)))) (.B 2 6 (.B 4 6 (.B 1 7
 (.P 0xcba9867540213 0xcba9867540213) (.B 2 7 (.P 0xcba9857640123 0xcba9865740123) (.B 4 7 (.B 1 8 (.P 0xcba9768540213 0xcba9687540213)
 (.B 2 8 (.P 0xcba9758640123 0xcba9685740123) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759643120 0xcba6985743120)
 (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9875a643120 0xcb6a985743120) (.B 4 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.P 0xca9875b643120 0xc6ba985743120) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.B 3 6 (.T 2 3 6) (.B 0 6 (.T 0 2 6) (.G 4 0x6430)))) (.B 4 6 (.B 1 7 (.P 0xcba9867540213
 0xcba9867540213) (.B 2 7 (.P 0xcba9867540213 0xcba9867540213) (.B 4 7 (.B 1 8 (.P 0xcba9768540213 0xcba9687540213) (.B 2 8 (.P 0xcba9768540213
 0xcba9687540213) (.B 4 8 (.B 1 9 (.P 0xcba8769540213 0xcba6987540213) (.B 2 9 (.P 0xcba8769540213 0xcba6987540213) (.B 4 9 (.B 1
 10 (.P 0xcb9876a540213 0xcb6a987540213) (.B 2 10 (.P 0xcb9876a540213 0xcb6a987540213) (.B 4 10 (.B 1 11 (.P 0xca9876b540213 0xc6ba987540213)
 (.B 2 11 (.P 0xca9876b540213 0xc6ba987540213) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))))) (.B 3 5 (.T 1 3 5) (.B 0 5 (.T 0 1 5) (.G 4 0x5430))))) (.B 2 5 (.P 0xcba9876543120
 0xcba9876543120) (.B 4 5 (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875643120 0xcba9875643120) (.B 4 6 (.B 1
 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P 0xcba9865743120 0xcba9857643120) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210)
 (.B 2 8 (.P 0xcba9765843120 0xcba9587643120) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8765943120 0xcba5987643120)
 (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98765a43120 0xcb5a987643120) (.B 4 10 (.B 1 11 (.P 0xca98765b43210
 0xc5ba987643210) (.B 2 11 (.P 0xca98765b43120 0xc5ba987643120) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))) (.G 4 0x5421))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case23 : Valid 0x30024012006 0x30008008028018 := ⟨tree23, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree24 : Tree 13 :=
 (.T 2 4 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case24 : Valid 0x2c02c00900c4052006 0x30028028028018 := ⟨tree24, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree25 : Tree 13 :=
 (.T 1 3 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case25 : Valid 0x1c00c01900c4052006 0x200230028028028018 := ⟨tree25, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree26 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case26 : Valid 0xe00c00900c4052026 0x300230128028028018 := ⟨tree26, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree27 : Tree 13 :=
 (.T 2 4 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case27 : Valid 0x5800c04c00901c40d2006 0x320230128028028038 := ⟨tree27, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree28 : Tree 13 :=
 (.T 1 3 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case28 : Valid 0x3800c00c02901c40d2006 0x400320630128028028038 := ⟨tree28, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree29 : Tree 13 :=
 (.T 0 1 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case29 : Valid 0x1c00c00c00901c40d2046 0x600320630328028028038 := ⟨tree29, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree30 : Tree 13 :=
 (.S 1 5 0x76530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case30 : Valid 0x1001800c00c00901c41d2006 0x640320630328028028078 := ⟨tree30, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree31 : Tree 13 :=
 (.S 2 5 0x76540)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case31 : Valid 0x2001800c00c00903c40d2006 0x100640320630328028128078 := ⟨tree31, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree32 : Tree 13 :=
 (.T 3 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case32 : Valid 0xc001800c08c04901c40d2006 0x300640320630328228128078 := ⟨tree32, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree33 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case33 : Valid 0x2008801800c08c00901c42d2086 0x700640320630728228128078 := ⟨tree33, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree34 : Tree 13 :=
 (.S 2 5 0x86540)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case34 : Valid 0x4008801800c08c00905c40d2086 0x200700640320630728228328078 := ⟨tree34, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree35 : Tree 13 :=
 (.T 3 4 8)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case35 : Valid 0x18008801800c18c08901c40d2086 0x600700640320630728628328078 := ⟨tree35, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree36 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.S 4 5 0x98732) (.B 3 9 (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.B 0 10 (.S 0 5 0xa8721) (.B 4 11 (.S 4 5 0xb8732) (.B 3 11 (.S 3 5
 0xba941) (.B 0 11 (.S 0 5 0xb8721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 5 11 (.S 5 5
 0xb9721) (.B 6 11 (.S 6 5 0xba921) (.G 5 0xb6530))) (.G 5 0xa6540))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 3 9 10) (.G 5 0xa9540)))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.P 0xcba9785643210 0xcba9785643210) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 6 10
 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba921) (.G 5 0xb6530))) (.B 5 11 (.S 5 5 0xba921) (.H 204873517356))) (.B 6 10 (.P 0xcba9785643210
 0xcba9785643210) (.G 5 0xa6540))) (.B 5 10 (.B 6 10 (.B 7 10 (.B 8 10 (.P 0xcb9a786543210 0xcb9a786543210) (.B 9 10 (.T 3 9 10) (.G
 5 0xa9821))) (.H 1043671018038)) (.B 5 11 (.S 5 5 0xba921) (.H 204873517356))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G
 5 0xa6540)))) (.B 8 9 (.P 0xcba9786543210 0xcba9786543210) (.G 5 0x98721))) (.B 5 10 (.B 6 10 (.P 0xcb9a786543210 0xcb9a786543210)
 (.B 9 10 (.T 3 9 10) (.G 5 0xa9640))) (.H 204873517014))) (.B 6 9 (.P 0xcba9785643210 0xcba9785643210) (.G 5 0x96540)))))))))))))
 (.B 0 10 (.S 0 5 0xa8721) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4 11 (.S 4 5 0xb8732) (.B 3 11 (.P 0xcab9876543210
 0xcab9876543210) (.B 0 11 (.S 0 5 0xb8721) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.S 4 5 0xc8732) (.B 0 12
 (.S 0 5 0xc8721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S
 6 5 0xa9721) (.G 5 0xa6530))) (.G 5 0x96540))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721)
 (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x96540))))) (.B 5 8 (.P 0xcba9657813042 0xcba9568713042) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B
 6 10 (.B 9 10 (.T 6 9 10) (.H 205009564614)) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 6 9 (.B 7 9 (.P 0xcba9658713042
 0xcba9658713042) (.B 5 10 (.B 6 10 (.B 7 10 (.T 5 7 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9721))) (.H 204802031300)) (.B 6 10 (.B 9 10
 (.T 6 9 10) (.G 5 0xa9540)) (.G 5 0xa6530)))) (.G 5 0x96540)))))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.P 0xcba9785643210 0xcba9785643210) (.B 5 9 (.B 6 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11
 (.S 6 5 0xba921) (.G 5 0xb6530))) (.B 9 10 (.T 5 9 10) (.H 205621784322))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530)))
 (.B 5 10 (.B 5 11 (.S 5 5 0xba921) (.H 204873517338)) (.H 204873517014))) (.B 6 9 (.P 0xcba9785643210 0xcba9785643210) (.G 5 0x96540)))))))))))))))))))))))
 (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa8721) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4 11 (.S 4 5 0xb8732) (.B 3 11
 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xb8721) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.S 4
 5 0xc8732) (.B 0 12 (.S 0 5 0xc8721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5
 0xa8721) (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.B 5 9 (.B 6 9
 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x96530))))) (.B 5 8 (.P 0xcba9657813042 0xcba9568713042) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.P 0xcba9785643210 0xcba9785643210)
 (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G
 5 0xa6530))) (.B 7 9 (.T 5 7 9) (.H 1463590725858))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T
 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.P 0xcba9785643210 0xcba9785643210) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 6 10
 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba921) (.G 5 0xb6530))) (.B 7 10 (.B 8 10 (.P 0xcba9657813042 0xcba9568713042) (.H 1461903448392))
 (.H 1461905232984))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))) (.B 5 10 (.B 6 10 (.B 7 10 (.B 8 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.H 1043339576739)) (.B 9 10 (.T 5 9 10) (.H 205350414886))) (.B 6 10 (.P
 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530)))) (.B 8 9 (.P 0xcba9786543210 0xcba9786543210) (.G 5 0x98721))) (.B 7 9 (.B 8 9
 (.P 0xcba9568713042 0xcba9657813042) (.H 1461869436168)) (.H 1461871220760))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5
 0x96530))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case36 : Valid 0x11008801800c18c00901c40d2186 0xe00700640320630f28628328078 := ⟨tree36, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree37 : Tree 13 :=
 (.S 1 5 0x96530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case37 : Valid 0x4010008801800c18c00901c44d2086 0xf00700640320630f28628328178 := ⟨tree37, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree38 : Tree 13 :=
 (.S 2 5 0x96540)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case38 : Valid 0x8010008801800c18c00909c40d2086 0x400f00700640320630f28628728178 := ⟨tree38, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree39 : Tree 13 :=
 (.S 4 5 0x98732)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case39 : Valid 0x20010008801800c38c00901c40d2086 0xc00f00700640320630f28e28728178 := ⟨tree39, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree40 : Tree 13 :=
 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.B 0 10 (.S 0 5 0xa9721) (.B 1 11
 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4 11 (.S 4 5 0xb8732) (.B 3 11 (.S 3 5 0xba941) (.B 0 11 (.S 0 5 0xb9721) (.B 1 12
 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.S 4 5 0xc8732) (.B 3 12 (.S 3 5 0xca941) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8
 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 7 9 (.T 0 7 9) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1043671017732)) (.G 5 0xa6540)))))
 (.B 5 11 (.S 5 5 0xb8721) (.H 204869539898))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.B 9 10
 (.T 3 9 10) (.G 5 0xa9721))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1043671017732)) (.G 5 0xa6540))))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210
 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.P 0xcb87a96534120 0xcb87a96534120) (.B 6 9 (.P 0xcb87a95634120 0xcb87a95634120)
 (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1043671017732)) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6540)))))))
 (.B 7 8 (.T 4 7 8) (.H 1463004876784))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530)))))))))))))))) (.B 0 10 (.S 0
 5 0xa9721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 205005587174))
 (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa8721) (.H 204869539574))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 10 (.B 6 10 (.B 7 10 (.T 5 7 10)
 (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.H 204737774971)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8530)) (.G 5 0xa6530)))) (.G 5 0x86530)))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 5 8 9) (.G
 5 0x98721))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1043339576756)) (.B
 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))))))) (.B 7 8 (.T 4 7 8) (.H 1463004876784))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86530))))))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10
 (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 5 10 (.S 5 5 0xa8721)
 (.B 9 10 (.T 3 9 10) (.G 5 0xa9540)))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721)))
 (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9821) (.G
 5 0xa6540))) (.G 5 0x96540)))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B
 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6540))) (.B 5 10 (.S 5 5 0xa9821) (.H 204873517014))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x96540))) (.B 7 8 (.T 4 7 8) (.H 1463004876784))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530)))))))
 (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8
 9 (.B 7 10 (.T 0 7 10) (.B 8 10 (.B 9 10 (.T 8 9 10) (.G 5 0xa9721)) (.G 5 0xa8721))) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 6 8
 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9
 (.T 6 8 9) (.B 7 10 (.T 0 7 10) (.H 1043671018038))) (.G 5 0x96540)))) (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 6
 10 (.B 7 10 (.T 0 7 10) (.B 9 10 (.T 6 9 10) (.H 1043739041838))) (.B 7 10 (.T 0 7 10) (.H 1462978505862))) (.G 5 0x96540))))) (.B
 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.B 7 10 (.T 0 7 10) (.B 8 10 (.B 9 10 (.T 8 9 10) (.G 5 0xa9721)) (.G
 5 0xa8721))) (.G 5 0x98721))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 7 10 (.T 0 7 10) (.H 1043671018038))) (.G 5 0x96540)))) (.G 5 0x86530))))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 8 9 (.T 5 8 9) (.B 7 10 (.T 0 7 10) (.H
 1043671018038))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96540)))) (.B 7 8 (.T 4 7 8) (.H 1463004876784))) (.B 6 8 (.P
 0xcba9875643210 0xcba9875643210) (.G 5 0x86530)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9
 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.G 5 0x96540))) (.B 5 10 (.S 5 5 0xa8721) (.H 204869539574)))
 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014)))
 (.B 6 9 (.B 6 10 (.S 6 5 0xa9821) (.H 204737774971)) (.G 5 0x96540)))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210)
 (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9821) (.H
 204873517014))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96540))) (.B 7 8 (.T 4 7 8) (.H 1463004876784))) (.B 6 8 (.P
 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case40 : Valid 0x10010008801800c18c10901c40d2086 0x2c00f00700640322630f28e28728178 := ⟨tree40, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree41 : Tree 13 :=
 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 0 10 (.S 0 5 0xa9721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H
 205005587174)) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa8721) (.H 204869539574))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 10 (.B 6 10 (.B 7
 10 (.T 5 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.H 204737774971)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8530)) (.G 5 0xa6530))))
 (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 7 9 (.T 0 7 9) (.B 8
 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1043339576756))
 (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))))))) (.B 7 8 (.T 4 7 8) (.H 1463004876784))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86530))))))))))) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204971574950)) (.G 5 0x96530)))
 (.B 5 9 (.S 5 5 0x98721) (.H 204869539250))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G
 5 0x98721))) (.H 204737774953)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530)))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210
 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.B 8 9 (.T
 5 8 9) (.H 205583794658))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))) (.B 7 8 (.T 4 7 8) (.H 1463004876784)))
 (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530)))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case41 : Valid 0x10008801800c18c00901c40d2086 0x3c00f00700640322631f28e28728178 := ⟨tree41, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree42 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba7986534120
 0xcba8796534120) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb97a86534120 0xcb8a796534120) (.B 0 10 (.S 0 5 0xa8721) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4
 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca97b86534120 0xc8ba796534120) (.B 0 11 (.S 0 5 0xb8721) (.B 1 12 (.S 1 5
 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.P 0xba98c76543210 0x8cba976543210) (.B 3 12 (.P 0xba97c86534120 0x8cba796534120) (.B
 5 6 (.T 1 5 6) (.B 5 7 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530)))
 (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10)
 (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.P 0xcba9786534120 0xcba9786534120)
 (.B 6 8 (.P 0xcba9785634120 0xcba9785634120) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5
 5 0xba921) (.B 6 11 (.S 6 5 0xba921) (.G 5 0xb6530))) (.B 9 10 (.T 5 9 10) (.H 205350414886))) (.B 6 10 (.P 0xcba9785634120 0xcba9785634120)
 (.G 5 0xa6530))) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 625265215770)) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))))
 (.B 8 9 (.P 0xcba9786534120 0xcba9786534120) (.G 5 0x98721))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T
 5 9 10) (.G 5 0xa9630))) (.H 204737774955))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))))))))))))))))))))))))))))
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 0 9 (.P 0xcba7896534120
 0xcba7896534120) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.S 3 5 0xa9841) (.B 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 3 11 (.S 3 5 0xb9841) (.B 0 11 (.S 0 5 0xba721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B
 5 11 (.S 5 5 0xb8721) (.B 6 11 (.S 6 5 0xb9821) (.G 5 0xb6530))) (.G 5 0x96540))) (.B 5 9 (.S 5 5 0x98721) (.H 204873516672))) (.B
 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5
 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 11 (.S 5 5 0xb9821) (.B 6 11 (.S 6 5 0xb9821) (.G 5 0xb6530))) (.B 5 11 (.S 5 5 0xb9821) (.H 204873517338)))
 (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96540))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3
 8 9) (.G 5 0x98640))) (.H 204873516672))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86540))))))))) (.B 5 6 (.T 1 5 6)
 (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.G
 5 0x96540))) (.B 5 9 (.S 5 5 0x98721) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540))))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821)
 (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9821) (.H 204873517014))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96540))) (.B
 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98640))) (.H 204873516672))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86540)))))))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9721) (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xb9721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 10 (.S 5
 5 0xa8721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 205009564596)) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa8721) (.H 204873516996))) (.B 6
 8 (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 6 8 10) (.H 1043739042144))) (.H 204802031299)) (.B 6 10
 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.G 5 0xa6530)))) (.G 5 0x86540))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B
 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 205009564596)) (.G 5 0xa6530))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba821) (.B 6 11 (.S 6 5 0xba821) (.G 5 0xb6530))) (.B 8 10 (.T 5 8 10) (.H
 205621784304))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))))) (.B 5 10 (.B 5 11 (.S 5 5 0xba821) (.H 204873517320))
 (.H 204873516996))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86540)))))))))))))) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B
 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204975552372)) (.G 5 0x96530))) (.B 5 9 (.S 5 5 0x98721) (.H 204873516672)))
 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.H 204802031281)) (.B 6 9 (.B 8 9 (.T
 6 8 9) (.G 5 0x98540)) (.G 5 0x96530))) (.G 5 0x86540))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9 (.B
 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.B 8 9 (.T 5 8 9) (.H 205587772080))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x96530))) (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.H 204873516996)) (.H 204873516672))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86540)))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case42 : Valid 0x8008801800c08c08901c40d2086 0x1600700640321630728628328078 := ⟨tree42, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree43 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa8721) (.B 3 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 0 11 (.S
 0 5 0xb8721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6
 5 0xa9721) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721)
 (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S
 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530)))
 (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G
 5 0xa6530))) (.B 7 9 (.T 5 7 9) (.H 1463590725858))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T
 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530)))))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9
 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9821) (.H 204737774955))) (.B 6
 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B
 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530))) (.B 8 9 (.T 5 8 9) (.H 1463590830816))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210)
 (.B 5 9 (.B 6 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba921) (.G 5 0xb6530))) (.B 9 10 (.T 5 9 10) (.H 205350414886)))
 (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T
 5 9 10) (.G 5 0xa9630))) (.H 204737774955))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))))))))))))))))))) (.B 1
 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530)))
 (.B 5 9 (.S 5 5 0x98721) (.H 204737774936))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G
 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5
 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.B 8 9 (.T 5 8 9) (.H 205350309892))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.H 204737774936)))
 (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case43 : Valid 0x8801800c08c00901c40d2086 0x1e00700640321630f28628328078 := ⟨tree43, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree44 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case44 : Valid 0x2008001800c08c00901c42d2006 0x7806403206307282281280f8 := ⟨tree44, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree45 : Tree 13 :=
 (.S 2 5 0x86540)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case45 : Valid 0x4008001800c08c00905c40d2006 0x2007806403206307282283280f8 := ⟨tree45, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree46 : Tree 13 :=
 (.B 3 8 (.T 3 4 8) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.S 4 5
 0x98732) (.B 3 9 (.B 0 9 (.P 0xcba8796534120 0xcba7986534120) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.S 4
 5 0xa8732) (.B 3 10 (.B 0 10 (.P 0xcb987a6534120 0xcb7a986534120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721)
 (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6540))) (.G 5 0x96540))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B
 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 4 7 8) (.B 5 9
 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa9721) (.B 8 10 (.B 9 10 (.T 8 9
 10) (.H 1882477518752)) (.H 1043339576756)))) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G
 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 6 7
 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))))) (.B 0 9 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 3
 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 11 (.S
 5 5 0xb8721) (.B 6 11 (.S 6 5 0xb8721) (.G 5 0xb6530))) (.B 5 11 (.S 5 5 0xb8721) (.H 204869539898))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908)))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 10 (.S
 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa8721) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa8721) (.H 204869539574))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908)))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5
 5 0x98721) (.B 6 9 (.S 6 5 0x98721) (.G 5 0x96530))) (.B 5 9 (.S 5 5 0x98721) (.H 204869539250))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B
 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case46 : Valid 0x10008001800c18c00901c40d2006 0x6007806403206307286283280f8 := ⟨tree46, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree47 : Tree 13 :=
 (.B 3 8 (.B 0 8 (.P 0xcba9786534120 0xcba9786534120) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 3 9 (.P 0xcba7986534120 0xcba8796534120) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10
 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb97a86534120 0xcb8a796534120) (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S
 2 5 0xb6540) (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca97b86534120 0xc8ba796534120) (.B 0 11 (.S 0 5 0xba921)
 (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.P 0xba98c76543210 0x8cba976543210) (.B 3 12 (.P 0xba97c86534120 0x8cba796534120)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 11 (.S 5 5 0xb8721) (.B 6 11 (.S 6 5 0xb8721) (.G 5 0xb6530))) (.B 5 11
 (.S 5 5 0xb8721) (.H 204873517320))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86540))) (.B 5 8 (.B 5 11 (.S 5 5 0xb8721)
 (.H 204869539880)) (.B 6 8 (.B 7 8 (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.B 9 10 (.T
 0 9 10) (.H 625877540742))) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1881865298720)) (.H 1462494693424))))) (.B 6 9 (.P 0xcba9785634120
 0xcba9785634120) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1881831286496)) (.H 1462460681200)))) (.B 5 11 (.B 6 11 (.B 7 11 (.T 5 7 11) (.B
 8 11 (.T 6 8 11) (.G 5 0xb8721))) (.H 204802031317)) (.H 204869539880))) (.G 5 0x86540)))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x76530))))))))))))) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B
 3 11 (.P 0xca97b86534120 0xc8ba796534120) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.P 0xba98c76543210 0x8cba976543210)
 (.B 3 12 (.P 0xba97c86534120 0x8cba796534120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 10 (.S 5 5 0xa8721) (.B 6
 10 (.S 6 5 0xa8721) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa8721) (.H 204873516996))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G
 5 0x86540))) (.B 5 8 (.B 5 10 (.S 5 5 0xa8721) (.H 204869539556)) (.B 6 8 (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9721) (.H 204869539556))
 (.B 6 9 (.P 0xcba9785634120 0xcba9785634120) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1881831286496)) (.H 1462460681200)))) (.B 5 10 (.B 6
 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.H 204802031299)) (.H 204869539556))) (.G 5 0x86540)))) (.B 6 7 (.P
 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))))))))))))) (.B 3 10 (.P 0xcb97a86534120 0xcb8a796534120) (.B 0 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.S 6 5 0x98721) (.G 5 0x96530)))
 (.B 5 9 (.S 5 5 0x98721) (.H 204873516672))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86540))) (.B 5 9 (.B 5 10 (.S 5
 5 0xa9721) (.H 204869539556)) (.H 204869539232))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))))) (.B 0 8
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.B
 3 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 0 11 (.S 0 5 0xb9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 10 (.S 5 5 0xa8721)
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.P 0xcba8975643210 0xcba8975643210) (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba721) (.B 6 11 (.S 6 5 0xba721)
 (.G 5 0xb6530))) (.B 7 10 (.T 5 7 10) (.H 205617806864))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))))))) (.B
 5 10 (.B 5 11 (.S 5 5 0xba721) (.H 204869539880)) (.H 204869539556))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))
 (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B
 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210)
 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.B 7 9 (.T 5 7 9) (.H 205583794640))) (.B 6
 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))))) (.B 5 9 (.B 5 10 (.S 5 5 0xa9721) (.H 204869539556)) (.H 204869539232)))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))))))) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.S 6 5 0x98721) (.G 5 0x96530)))
 (.B 7 8 (.T 5 7 8) (.H 205549782416))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 5 9 (.S 5 5 0x98721)
 (.H 204869539232)) (.H 204869538908))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case47 : Valid 0x8001800c08c00901c40d2006 0x16007806403216307286283280f8 := ⟨tree47, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree48 : Tree 13 :=
 (.B 3 7 (.P 0xcba9876534120 0xcba9876534120) (.B 0 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.S 2 5 0x86540) (.B 4 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 3 8 (.P 0xcba9786534120 0xcba9786534120) (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P
 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796534120 0xcba7986534120) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb987a6534120 0xcb7a986534120) (.B 0 10 (.S
 0 5 0xa8721) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca987b6534120
 0xc7ba986534120) (.B 0 11 (.S 0 5 0xb8721) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 3 12 (.P 0xba987c6534120 0x7cba986534120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10
 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.B 5 9
 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.S 6 5 0xa9721) (.G 5 0xa6530))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6
 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))))) (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B
 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T
 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.P 0xcba9785643210 0xcba9785643210)
 (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G
 5 0xa6530))) (.B 7 9 (.T 5 7 9) (.H 1463590725858))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T
 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.P 0xcba9785643210 0xcba9785643210) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 6 10
 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba921) (.G 5 0xb6530))) (.B 9 10 (.T 5 9 10) (.H 205350414886))) (.B 6 10 (.P 0xcba9785634120
 0xcba9785634120) (.G 5 0xa6530))) (.B 5 10 (.B 6 10 (.B 7 10 (.B 8 10 (.P 0xcb9a786534120 0xcb9a786534120) (.B 9 10 (.T 5 9 10) (.G
 5 0xa9821))) (.H 624652890747)) (.B 9 10 (.T 5 9 10) (.H 205350414886))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))))
 (.B 8 9 (.P 0xcba9786543210 0xcba9786543210) (.G 5 0x98721))) (.B 5 10 (.B 6 10 (.P 0xcb9a786543210 0xcb9a786543210) (.B 9 10 (.T
 5 9 10) (.G 5 0xa9630))) (.H 204737774955))) (.B 6 9 (.P 0xcba9785643210 0xcba9785643210) (.G 5 0x96530))))))))))))))))))))))))))))
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796534120 0xcba7986534120)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb987a6534120 0xcb7a986534120) (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S
 2 5 0xb6540) (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca987b6534120 0xc7ba986534120) (.B 1 12 (.S 1 5 0xc6530)
 (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.P 0xba987c6534120 0x7cba986534120) (.B 5 6 (.T
 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 5 9 (.S
 5 5 0x98721) (.H 204737774936))) (.B 6 8 (.B 5 9 (.P 0xcba8976534120 0xcba8976534120) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530))
 (.G 5 0x96530))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821)
 (.B 6 10 (.S 6 5 0xa9821) (.G 5 0xa6530))) (.B 8 9 (.T 5 8 9) (.H 205350309892))) (.B 6 9 (.P 0xcba9875634120 0xcba9875634120) (.G
 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.H 204737774936))) (.B 6 8
 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))))))))))))))))))))))))))))) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.S 2 5 0x86540)
 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786534120 0xcba9786534120) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x96540) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796534120 0xcba7986534120)
 (.B 0 9 (.P 0xcba8796543210 0xcba7986543210) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa6540) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb987a6534120 0xcb7a986534120) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb6540) (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 3 11 (.P 0xca987b6534120 0xc7ba986534120) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc6540) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 3 12 (.P 0xba987c6534120 0x7cba986534120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9
 (.S 6 5 0x98721) (.G 5 0x96530))) (.B 7 8 (.T 5 7 8) (.H 205350204898))) (.B 6 8 (.P 0xcba9875634120 0xcba9875634120) (.G 5 0x86530)))
 (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x76530))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case48 : Valid 0x1800c00c00901c40d2006 0xb00640320e30328228128078 := ⟨tree48, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree49 : Tree 13 :=
 (.T 1 3 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case49 : Valid 0x6800c04c02900c40d2006 0x100320230128128028038 := ⟨tree49, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree50 : Tree 13 :=
 (.T 0 1 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case50 : Valid 0x4c00c04c00900c40d2046 0x300320230328128028038 := ⟨tree50, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree51 : Tree 13 :=
 (.S 1 5 0x76530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case51 : Valid 0x1004800c04c00900c41d2006 0x340320230328128028078 := ⟨tree51, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree52 : Tree 13 :=
 (.T 2 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case52 : Valid 0xa004800c0cc00902c40d2006 0x100340320230328128128078 := ⟨tree52, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree53 : Tree 13 :=
 (.T 0 2 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case53 : Valid 0x6804800c04c04902c40d2086 0x900340320a30328128128078 := ⟨tree53, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree54 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case54 : Valid 0x2006004800c04c04902c42d2006 0x980340320a303281281280f8 := ⟨tree54, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree55 : Tree 13 :=
 (.S 2 5 0x87540)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case55 : Valid 0x4006004800c04c04906c40d2006 0x200980340320a303281283280f8 := ⟨tree55, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree56 : Tree 13 :=
 (.T 3 4 8)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case56 : Valid 0x18006004800c14c0c902c40d2006 0x600980340320a303285283280f8 := ⟨tree56, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree57 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.S 4 5 0x98632) (.B 3 9 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S
 2 5 0xa7540) (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.S 3 5 0xa9741) (.B 0 10 (.S 0 5 0xa9821) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S
 2 5 0xb7540) (.B 4 11 (.S 4 5 0xb8632) (.B 3 11 (.S 3 5 0xb9741) (.B 0 11 (.S 0 5 0xb9821) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S
 2 5 0xc7540) (.B 4 12 (.S 4 5 0xc8632) (.B 3 12 (.S 3 5 0xc9741) (.B 0 12 (.S 0 5 0xc9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7)
 (.B 6 7 (.B 5 10 (.B 6 10 (.B 5 11 (.B 6 11 (.S 6 5 0xba741) (.B 10 11 (.T 5 10 11) (.H 1461414357640))) (.B 6 11 (.S 6 5 0xba741)
 (.G 5 0xb6530))) (.B 5 11 (.B 6 11 (.P 0xcab9876543210 0xcab9876543210) (.B 10 11 (.T 5 10 11) (.G 5 0xba630))) (.B 6 11 (.B 7 11
 (.T 6 7 11) (.G 5 0xb7540)) (.G 5 0xb6530)))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530))) (.B 5 8 (.P 0xcba9785620413
 0xcba9785620413) (.B 6 8 (.T 4 6 8) (.B 7 8 (.P 0xcba5678942301 0xcba5678942301) (.B 5 9 (.P 0xcba8695710324 0xcba7958602143) (.B
 6 9 (.P 0xcba5769831402 0xcba6587924031) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10 (.B 7 10 (.B 8 10 (.B 9 10 (.B 5
 11 (.B 6 11 (.B 5 12 (.S 5 5 0xcba21) (.B 6 12 (.S 6 5 0xcba41) (.G 5 0xc6530))) (.B 7 11 (.P 0xcba8695710324 0xcba7958602143) (.H
 204873934686))) (.B 6 11 (.P 0xcba7958602143 0xcba8695710324) (.G 5 0xb6530))) (.B 5 11 (.B 10 11 (.T 5 10 11) (.H 625877540797))
 (.B 6 11 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0xb6530)))) (.B 9 10 (.P 0xcba8967534120 0xcba8967534120) (.G 5 0xa9821))) (.B
 8 10 (.P 0xcba9785620413 0xcba9785620413) (.H 626107885982))) (.B 7 10 (.P 0xcba8967534120 0xcba8967534120) (.H 204873934668))) (.B
 6 10 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0xa6530)))))))))))))))))))))))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540)
 (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.S 3 5 0xa9741) (.B 0 10 (.B 2 11 (.S 2 5 0xb7540) (.B 4 11 (.S 4 5 0xb8632) (.B 3 11 (.S 3 5
 0xb9741) (.B 0 11 (.S 0 5 0xba821) (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.S 4 5 0xc8632) (.B 3 12 (.S 3 5 0xc9741) (.B 0 12 (.S 0 5
 0xca821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 5 9 (.B 6 10 (.B 5 11 (.S 5 5 0xb9821) (.B
 6 11 (.S 6 5 0xba741) (.G 5 0xb6530))) (.B 8 10 (.T 0 8 10) (.G 5 0xa8632))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540)))) (.B 6 8 (.T 4 6
 8) (.B 5 9 (.B 7 9 (.T 3 7 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9741))) (.B 8 10 (.T 0 8 10) (.G
 5 0xa8632))) (.B 8 10 (.T 0 8 10) (.H 1461720158550)))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540))))) (.B 5 8 (.P 0xcb9a785620413 0xcb9a785620413)
 (.B 6 8 (.T 4 6 8) (.B 5 9 (.B 6 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530))) (.B 8 10
 (.T 0 8 10) (.G 5 0xa8632))) (.B 8 10 (.T 0 8 10) (.H 1461720158550))) (.B 7 9 (.T 3 7 9) (.H 204873934650))) (.B 7 9 (.T 3 7 9)
 (.G 5 0x97540)))))))))))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 9 (.B 7 9 (.T 3 7 9) (.B 5 10 (.B 9 10 (.T 5 9
 10) (.H 1880781089824)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530)))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540))) (.B 5
 9 (.B 6 9 (.B 7 9 (.T 3 7 9) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 1880781089824)) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 205009564938)) (.G
 5 0xa6530)))) (.B 7 9 (.T 3 7 9) (.H 204873934650))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540)))))))))))) (.B 0 9 (.P 0xcba9785620413 0xcba9785620413)
 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0
 10 (.P 0xcb9a785620413 0xcb9a785620413) (.B 2 11 (.S 2 5 0xb7540) (.B 4 11 (.S 4 5 0xb8632) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 0 11 (.P 0xca9b785620413 0xc9ba785620413) (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.S 4 5 0xc8632) (.B 3 12 (.P 0xba9c876543210 0x9cba876543210)
 (.B 0 12 (.P 0xba9c785620413 0x9cba785620413) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 9 (.B 6 9 (.B 5 10 (.B 6 10 (.S
 6 5 0xa9741) (.B 9 10 (.T 5 9 10) (.H 1461414252646))) (.B 6 10 (.S 6 5 0xa9741) (.G 5 0xa6530))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530)))) (.B 6 9 (.B
 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))) (.B 5 8 (.P 0xcba9785620413 0xcba9785620413) (.B 6 8 (.T 4 6 8) (.B 5 9 (.B 6 9 (.B
 7 9 (.B 8 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530))) (.B 9 10 (.T 5 9 10) (.H 1461414252646)))
 (.B 6 10 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0xa6530))) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 1044080414417)) (.B 6 10 (.B 9 10
 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530)))) (.B 8 9 (.P 0xcba9785620413 0xcba9785620413) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 1044080414417))
 (.B 6 10 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0xa6530))))) (.B 7 9 (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B
 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 7 10 (.B 9 10 (.T 7 9 10) (.H 204738194855)) (.G 5 0xa7540))) (.H 204873934650))) (.B 6 9 (.P
 0xcba9785620413 0xcba9785620413) (.G 5 0x96530))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case57 : Valid 0x11006004800c14c04902c40d2106 0xe00980340320a30b285283280f8 := ⟨tree57, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree58 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.S 4 5 0x98632) (.B 3 9 (.B 0 9 (.P 0xcba8967534120 0xcba8967534120) (.B
 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.S 3 5 0xa9741) (.B 0 10 (.B 1 11 (.S 1 5 0xb6530)
 (.B 2 11 (.S 2 5 0xb7540) (.B 4 11 (.S 4 5 0xb8632) (.B 3 11 (.S 3 5 0xb9741) (.B 0 11 (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B
 6 7 (.B 5 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 5 11 (.S 5 5 0xb9821) (.B 6 11 (.S 6 5 0xba741) (.B 10 11 (.T 0 10 11)
 (.H 1461720473478)))) (.B 6 11 (.P 0xcab9876543210 0xcab9876543210) (.B 10 11 (.T 0 10 11) (.G 5 0xba632))))) (.B 7 9 (.T 3 7 9)
 (.G 5 0x97540))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 6 9 (.B 7 9 (.T 3 7 9) (.B 8
 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.B 8 10 (.T 7 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821))) (.B 9 10 (.T
 6 9 10) (.G 5 0xa9741))) (.B 6 11 (.P 0xcab9876543210 0xcab9876543210) (.B 10 11 (.T 0 10 11) (.G 5 0xba632))))))) (.B 7 9 (.T 3
 7 9) (.H 204873934650))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540))) (.H 204904073762))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))))) (.B 5 6 (.T
 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 5 9 (.B 5 11 (.S 5 5 0xb9821) (.B 6 11 (.B 7 11 (.T 6 7 11) (.G 5 0xb7540)) (.G 5 0xb6530)))
 (.B 7 9 (.T 3 7 9) (.G 5 0x97540))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 5 11 (.S 5
 5 0xb9821) (.B 7 11 (.B 8 11 (.T 7 8 11) (.H 205039599398)) (.G 5 0xb7540))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540))) (.H 204904073762)))
 (.B 6 8 (.T 4 6 8) (.G 5 0x86530))))))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821)
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530))) (.B 7 9 (.T 3 7 9) (.G 5 0x97540))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))
 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 205005587174)) (.G 5 0xa7540)))
 (.B 7 9 (.T 3 7 9) (.G 5 0x97540))) (.H 204904073762))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))))))))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 5 6 (.T 1 5 6) (.B
 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 5 9 (.B 6 9 (.B 8 9 (.T 5 8 9) (.B 6 10 (.S 6 5 0xa9741) (.H 1461821253984)))
 (.B 8 9 (.T 5 8 9) (.G 5 0x98632))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9741) (.B 9 10 (.T
 0 9 10) (.H 1461720368484)))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 6 8 (.T
 4 6 8) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 8 9 (.T 5 8 9) (.B 9 10 (.T 0 9 10) (.H 1044080414417))) (.B
 7 9 (.B 8 9 (.T 7 8 9) (.B 9 10 (.T 0 9 10) (.H 1044080414417))) (.B 6 10 (.B 7 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10
 (.T 0 9 10) (.G 5 0xa9741))) (.B 7 10 (.B 8 10 (.T 7 8 10) (.G 5 0xa8632)) (.B 9 10 (.T 0 9 10) (.G 5 0xa9741)))))) (.H 204904073762)))
 (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 5 10 (.B 8 10
 (.T 5 8 10) (.H 1461414042712)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530)))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))
 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1461414042712)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 205005587174))
 (.G 5 0xa7540))) (.H 204904073762))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))))))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B
 5 8 (.B 6 8 (.T 4 6 8) (.B 5 9 (.B 8 9 (.T 5 8 9) (.H 1461414042694)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))))
 (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 8 9 (.T 5 8 9) (.H 1461414042694)) (.B 7 9 (.B
 8 9 (.T 7 8 9) (.H 204971574950)) (.G 5 0x97540))) (.H 204904073762))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case58 : Valid 0x10006004800c14c04902c40d2006 0xf00980340320a30b285283281f8 := ⟨tree58, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree59 : Tree 13 :=
 (.P 0xcba9867534120 0xcba9867534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case59 : Valid 0x8006004800c04c0c902c40d2006 0x1600980340321a303285283280f8 := ⟨tree59, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree60 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8967534120 0xcba8967534120)
 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a67534120
 0xcb8a967534120) (.B 0 10 (.S 0 5 0xa9821) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb7540) (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 3 11 (.P 0xca98b67534120 0xc8ba967534120) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.P 0xba98c76543210 0x8cba976543210)
 (.B 3 12 (.P 0xba98c67534120 0x8cba967534120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B
 7 9 (.B 5 10 (.B 7 10 (.S 7 5 0xa9632) (.B 8 10 (.T 5 8 10) (.G 5 0xa8741))) (.B 6 10 (.S 6 5 0xa8741) (.G 5 0xa6530))) (.B 8 9 (.T
 0 8 9) (.G 5 0x98741)))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.G 5 0x98741)))
 (.B 8 9 (.T 0 8 9) (.G 5 0x98632))))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.S 6 5 0x98741) (.B 8 9 (.T 0
 8 9) (.H 1461720263490)))) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.G 5 0x98632))))) (.B 5 8 (.B 6 8 (.B
 6 9 (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10 (.S 6 5 0xa9841) (.B 8 10 (.T 5 8 10) (.H 1044359216984))) (.B 6 10 (.S 6 5 0xa9841) (.G
 5 0xa6530)))) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1044325205084)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1044325205084))
 (.G 5 0xa6530))))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.B 6 9 (.B 7 9 (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10 (.B 8 10 (.T
 5 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821))) (.B 7 10 (.P 0xcba9867534120 0xcba9867534120) (.H 204873934668))) (.B 6 10 (.B 9 10
 (.T 6 9 10) (.H 625393728426)) (.G 5 0xa6530)))) (.B 8 9 (.T 0 8 9) (.G 5 0x98741))) (.B 8 9 (.T 0 8 9) (.G 5 0x98632))))) (.B 6
 8 (.B 7 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 7 9 (.B 6 10 (.S 6 5 0xa9841) (.B 7 10 (.S 7 5 0xa9832) (.H 204873934668)))
 (.B 8 9 (.T 0 8 9) (.H 1881087205626))) (.B 8 9 (.T 0 8 9) (.H 1461720263490)))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B
 6 9 (.B 7 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.G 5 0x98741))) (.B 8 9 (.T 0 8 9) (.H 1461720263490))))) (.B
 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.G 5 0x98632))))))))))))))))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10
 (.S 2 5 0xa7540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a67534120 0xcb8a967534120) (.B 0 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb7540) (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca98b67534120
 0xc8ba967534120) (.B 0 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.P 0xba98c76543210
 0x8cba976543210) (.B 3 12 (.P 0xba98c67534120 0x8cba967534120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 9 (.B 6 9 (.B
 5 10 (.B 6 10 (.S 6 5 0xa9741) (.B 9 10 (.T 5 9 10) (.H 1461414252646))) (.B 6 10 (.S 6 5 0xa9741) (.G 5 0xa6530))) (.B 5 10 (.B
 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G
 5 0xa6530)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821)
 (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530))) (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1044325205084))
 (.G 5 0xa6530))))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530))) (.G 5 0x96530)))
 (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855))
 (.G 5 0xa6530))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.H 204873934650))) (.B 6 9 (.B 5 10 (.P 0xcb9a867534120 0xcb9a867534120)
 (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.B 6 9 (.B 7 9 (.B 6 10 (.S 6
 5 0xa9841) (.B 7 10 (.S 7 5 0xa9832) (.H 204873934668))) (.B 8 9 (.T 6 8 9) (.B 6 10 (.S 6 5 0xa9841) (.B 7 10 (.B 8 10 (.T 7 8 10)
 (.H 625570703968)) (.H 204873934668))))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.H 204873934650))) (.B 5 9 (.B 6 9 (.B 8 9
 (.T 6 8 9) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 625393728426)) (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530)))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1881087100686)) (.G 5 0xa6530)))) (.B 6
 9 (.B 8 9 (.T 6 8 9) (.H 1881087100668)) (.G 5 0x96530)))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.B 5 9 (.B 6 9 (.B 7 9 (.B
 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530))) (.B 7 10 (.P 0xcba9867534120 0xcba9867534120)
 (.H 204873934668))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530))) (.B 5 10 (.B 6 10 (.B 7 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9740))) (.B 9 10 (.T 5 9 10) (.H 1461414252646))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H
 204738194855)) (.G 5 0xa6530)))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.H 204873934650))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case60 : Valid 0x1006004800c04c04902c40d2106 0x1e00980340321a30b285283280f8 := ⟨tree60, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree61 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8967534120 0xcba8967534120)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb98a67534120 0xcb8a967534120) (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S
 2 5 0xb7540) (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca98b67534120 0xc8ba967534120) (.B 1 12 (.S 1 5 0xc6530)
 (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.P 0xba98c76543210 0x8cba976543210) (.B 3 12 (.P 0xba98c67534120 0x8cba967534120) (.B 5 6 (.T
 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.S 6 5 0x98741) (.B 8 9 (.T 5 8 9) (.H 1461414147652))) (.B 6
 9 (.S 6 5 0x98741) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B
 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.G 5 0x86530))) (.B 5 8 (.B
 6 8 (.B 7 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120)
 (.H 204873934650))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.B 7 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 5 8 9) (.G 5 0x98740))) (.B 8 9 (.T 5 8 9) (.H 1461414147652))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))))
 (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.H 204873934632))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B
 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case61 : Valid 0x6004800c04c04902c40d2006 0x1f00980340321a30b285283281f8 := ⟨tree61, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree62 : Tree 13 :=
 (.T 0 2 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case62 : Valid 0x2804800c04c00902c40d2086 0xd00340320a30728128128078 := ⟨tree62, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree63 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case63 : Valid 0x2002004800c04c00902c42d2006 0xd80340320a307281281280f8 := ⟨tree63, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree64 : Tree 13 :=
 (.S 2 5 0x87540)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case64 : Valid 0x4002004800c04c00906c40d2006 0x200d80340320a307281283280f8 := ⟨tree64, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree65 : Tree 13 :=
 (.B 3 8 (.T 3 4 8) (.B 0 8 (.P 0xcba9785620413 0xcba9785620413) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.S 4 5
 0x98632) (.B 3 9 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.B 0 10 (.P 0xcb8765a942301
 0xcb65a98742301) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb7540) (.B 4 11 (.S 4 5 0xb8632) (.B 3 11 (.S 3 5 0xba941) (.B 0 11
 (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.S 4 5 0xc8632) (.B 3 12 (.S 3 5 0xca941) (.B 0 12 (.S 0 5 0xcb921) (.B 5 6 (.T 1 5 6) (.B 5
 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540))
 (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 205006110434)) (.G 5 0xa7540)))) (.B 6 9 (.P 0xcab9785620413 0xcab9785620413) (.B 7 9 (.B 8 9 (.T
 7 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.B 9 10 (.T 3 9 10) (.G 5 0xa9821))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.B 7 10
 (.B 8 10 (.T 7 8 10) (.H 205006110434)) (.G 5 0xa7540))))) (.B 8 9 (.P 0xcab9785620413 0xcab9785620413) (.B 5 10 (.B 8 10 (.T 5 8
 10) (.B 9 10 (.T 3 9 10) (.G 5 0xa9821))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 205006110434))
 (.G 5 0xa7540)))))))) (.H 204903550502))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.G 5 0x76530)))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T
 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 6 9 (.B 5 10 (.B 5 11 (.S 5 5 0xba821) (.B 6 11 (.S 6 5 0xb9741) (.G 5 0xb6530)))
 (.B 6 10 (.S 6 5 0xa9741) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 205006110434)) (.G 5 0xa7540)))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 5 10
 (.B 8 10 (.T 5 8 10) (.B 9 10 (.T 3 9 10) (.G 5 0xa9821))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.B 7 10 (.B 8 10 (.T 7
 8 10) (.H 205006110434)) (.G 5 0xa7540))))) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 3 9 10) (.G 5 0xa9741))) (.B 8 10
 (.T 5 8 10) (.B 9 10 (.T 3 9 10) (.H 1044216574098)))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.B 7 10 (.B 8 10 (.T 7 8 10)
 (.H 205006110434)) (.G 5 0xa7540)))))) (.H 204903550502))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.G 5 0x76530)))))))))) (.B 0 10 (.P
 0xcba9785620413 0xcba9785620413) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 5 10 (.B 6 10 (.B 7
 10 (.T 6 7 10) (.H 204737879945)) (.B 8 10 (.T 5 8 10) (.G 5 0xa8630))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530))))
 (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.G 5 0x76530))))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.S 4 5 0xa8632)
 (.B 3 10 (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B
 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 205006110434))
 (.G 5 0xa7540)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204972098210)) (.G 5 0x97540)))) (.H
 204903550502))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.G 5 0x76530))))) (.B 0 10 (.B 3 11 (.P 0xcab9876543210 0xcab9876543210) (.B
 0 11 (.P 0xc9ba785620413 0xca9b785620413) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5
 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 5 11 (.S 5 5 0xb9821) (.B 6 11 (.S 6 5 0xba741) (.G 5 0xb6530))) (.B 7 10 (.B 8 10 (.T 7
 8 10) (.G 5 0xa8632)) (.H 1461882368452)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204972098210))
 (.G 5 0x97540)))) (.H 204903550502))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.G 5 0x76530)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5
 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G
 5 0xa6530))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204972098210)) (.G 5 0x97540)))) (.H 204903550502)))
 (.B 6 8 (.T 4 6 8) (.G 5 0x86530))) (.G 5 0x76530)))))))))) (.B 0 9 (.P 0xcba9785620413 0xcba9785620413) (.B 2 10 (.S 2 5 0xa7540)
 (.B 4 10 (.S 4 5 0xa8632) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a785620413 0xcb9a785620413) (.B 2 11 (.S
 2 5 0xb7540) (.B 4 11 (.S 4 5 0xb8632) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.P 0xca9b785620413 0xc9ba785620413)
 (.B 2 12 (.S 2 5 0xc7540) (.B 4 12 (.S 4 5 0xc8632) (.B 3 12 (.P 0xba9c876543210 0x9cba876543210) (.B 0 12 (.P 0xba9c785620413 0x9cba785620413)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.T 4 6 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204737879927)) (.B
 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B 6 9 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0x96530)))) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))
 (.G 5 0x76530)))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case65 : Valid 0x10002004800c14c00902c40d2006 0x600d80340320a307285283280f8 := ⟨tree65, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree66 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 0 9 (.P 0xcba7659842301
 0xcba6598742301) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.S 3
 5 0xa9841) (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 7 9 (.B 8 9 (.T
 3 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa8741) (.B 7 10 (.B 8 10 (.T 0 8 10) (.B 9 10 (.T 7 9 10) (.G 5 0xa9821))) (.H
 1461882368452))))) (.B 8 9 (.T 3 8 9) (.G 5 0x98741))) (.B 7 9 (.B 8 9 (.T 3 8 9) (.B 7 10 (.B 8 10 (.T 0 8 10) (.B 9 10 (.T 7 9
 10) (.G 5 0xa9821))) (.B 8 10 (.T 0 8 10) (.G 5 0xa8741)))) (.G 5 0x97540)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.B 8
 10 (.T 0 8 10) (.H 625570703968)))) (.B 8 9 (.T 3 8 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 0 8 10) (.H 625604715868))) (.B
 8 10 (.T 0 8 10) (.H 1045440804210)))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 8 9 (.T 3 8 9) (.B 5 10 (.B 8 10 (.T 0 8 10) (.B
 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.B 8 10 (.T 0 8 10) (.H 1881087100686)))) (.B 8 9 (.T 3 8 9) (.H 1881087100668)))) (.B 6 9 (.B
 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.B 8 10 (.T 0 8 10) (.H 625570703968)))) (.B 8 9 (.T 3 8 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B
 8 10 (.T 0 8 10) (.H 625604715868))) (.B 8 10 (.T 0 8 10) (.H 1045440804210))))))) (.G 5 0x76530)))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T
 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa8741) (.G 5 0xa6530))) (.B 7 9 (.B 8 9 (.T 3
 8 9) (.B 5 10 (.B 7 10 (.B 8 10 (.T 5 8 10) (.B 9 10 (.T 7 9 10) (.G 5 0xa9821))) (.H 204737879945)) (.B 6 10 (.S 6 5 0xa8741) (.G
 5 0xa6530)))) (.G 5 0x97540))) (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530))) (.B
 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.B 8 9 (.T 3 8 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 8 10 (.T
 5 8 10) (.H 1045440804210))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530))))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5
 9 (.B 8 9 (.T 3 8 9) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 625393728426)) (.B 6 10 (.S 6 5 0xa8741) (.G 5 0xa6530)))) (.B 8 9 (.T 3 8
 9) (.H 1881087100668)))) (.B 7 8 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 625570703968)) (.H
 204737879945)))) (.B 8 9 (.T 3 8 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1045440804210))
 (.H 204737879945))))) (.B 5 9 (.B 8 9 (.T 3 8 9) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 625393728426)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G
 5 0xa7530)) (.G 5 0xa6530)))) (.B 8 9 (.T 3 8 9) (.H 1881087100668)))))) (.G 5 0x76530)))))))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S
 0 5 0xa9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa8741)
 (.G 5 0xa6530))) (.B 6 9 (.S 6 5 0x98741) (.B 7 9 (.B 6 10 (.S 6 5 0xa8741) (.B 7 10 (.B 9 10 (.T 7 9 10) (.G 5 0xa9632)) (.H 204737879945)))
 (.H 1461848356228)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 625570703968)) (.B 6 10 (.S
 6 5 0xa9741) (.G 5 0xa6530))))) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 8 10 (.T 5 8 10)
 (.H 1044828584196))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530)))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9
 (.S 6 5 0x98741) (.B 5 10 (.B 6 10 (.S 6 5 0xa8741) (.B 9 10 (.T 5 9 10) (.G 5 0xa9632))) (.B 6 10 (.S 6 5 0xa8741) (.G 5 0xa6530))))
 (.B 8 9 (.T 0 8 9) (.H 1881087100668)))) (.B 7 8 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H
 625570703968)) (.H 204737879945)))) (.B 8 9 (.T 0 8 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 7 10 (.B 8 10 (.T 7 8
 10) (.H 1044828584196)) (.H 204737879945))))) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.G 5 0x98741))) (.B 5 10 (.B
 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 9 10 (.T 5 9 10) (.G 5 0xa9632))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530))
 (.G 5 0xa6530)))) (.B 8 9 (.T 0 8 9) (.H 1881087100668)))))) (.G 5 0x76530))))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540)
 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204737879927)) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530)))) (.B 6 9 (.B
 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G 5 0x96530))) (.G 5 0x76530))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case66 : Valid 0x9002004800c04c08902c40d2106 0x1600d80340321a307285283280f8 := ⟨tree66, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree67 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 0 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 3 10 (.S 3 5 0xa9841) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11
 (.S 2 5 0xb7540) (.B 3 11 (.S 3 5 0xb9841) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 8
 9 (.T 3 8 9) (.H 1880780984830))) (.B 7 8 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.B 5 10 (.S 5
 5 0xa9821) (.B 6 10 (.B 5 11 (.S 5 5 0xb9821) (.B 6 11 (.S 6 5 0xba741) (.B 7 11 (.B 8 11 (.T 7 8 11) (.H 1046053024242)) (.H 1461916380676))))
 (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1045440804210)) (.H 1461882368452)))))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.B 8 9 (.T
 3 8 9) (.H 204874144584)))) (.B 5 9 (.B 7 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98740))) (.H 204907528896))))
 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.G 5 0x76530))))))))))) (.B 0 9 (.B 1 10 (.S 1
 5 0xa6530) (.B 2 10 (.S 2 5 0xa7540) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 6 9 (.S 6 5 0x98741) (.B 6 10 (.S 6 5 0xa8741) (.B 9 10
 (.T 0 9 10) (.G 5 0xa9632)))) (.B 7 8 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S
 6 5 0xa9741) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 625570703968)) (.H 1461882368452)))))) (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821)
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 0 9 10) (.H 626216935576))) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1044828584196)) (.H 1461882368452))))))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9741) (.B 7 10 (.B 8 10 (.T 7 8 10)
 (.B 9 10 (.T 0 9 10) (.H 626006053398))) (.H 1461882368452))))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1044828584196)) (.H 1461882368452))))) (.H 1461848356228))))
 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98741))) (.B 8 9 (.T 5 8 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1881187986816))
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9632))))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9741) (.B 9 10
 (.T 0 9 10) (.H 1461720368484)))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632))))))) (.B 6 8
 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.B 7 8 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 7 10 (.B 8 10 (.T 7 8 10) (.B 9 10 (.T 0 9 10) (.H 626006053398)))
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9741)))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10
 (.T 0 9 10) (.G 5 0xa9632))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 0 9 10) (.H 626216935576))) (.B 7 10 (.B 8 10 (.T 7 8 10)
 (.H 1044828584196)) (.H 1461882368452))))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 0 9 10) (.G 5 0xa9741))) (.B 9 10 (.T 0 9 10)
 (.G 5 0xa9632))))) (.G 5 0x87540)))) (.G 5 0x76530)))) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.P 0xcab9876543210
 0xcab9876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H
 1880780984848)) (.H 204907529220))) (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5
 0xa6530))) (.B 6 9 (.B 5 10 (.B 5 11 (.S 5 5 0xba821) (.B 6 11 (.S 6 5 0xb9741) (.G 5 0xb6530))) (.B 6 10 (.S 6 5 0xa9741) (.G 5
 0xa6530))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 8 10 (.T 5 8 10) (.H 1044828584196)))
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530)))) (.H 1461848356228)))) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1880780984848))
 (.H 204907529220)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.B 7 8 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 204737879945)) (.B 7 10
 (.B 8 10 (.T 7 8 10) (.H 204874039644)) (.H 204737879945))) (.G 5 0x87540)))) (.G 5 0x76530))))))))))) (.B 3 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 5 9 (.B
 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G
 5 0x96530))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.B 7 8 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204737879927)) (.B 7 9 (.B 8 9 (.T
 7 8 9) (.H 204874039626)) (.H 204737879927))) (.G 5 0x87540)))) (.G 5 0x76530)))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case67 : Valid 0x8002004800c04c08902c40d2006 0x1700d80340321a307285283281f8 := ⟨tree67, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree68 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.B 2 10 (.S 2 5 0xa7540) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.B 5
 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 6 9 (.S 6 5 0x98741) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10)
 (.H 1044325205084)) (.B 6 10 (.S 6 5 0xa8741) (.G 5 0xa6530))))) (.B 6 9 (.B 5 10 (.B 6 10 (.S 6 5 0xa9741) (.B 8 10 (.T 5 8 10)
 (.G 5 0xa8632))) (.B 6 10 (.S 6 5 0xa9741) (.G 5 0xa6530))) (.B 8 9 (.T 0 8 9) (.G 5 0x98632)))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.S 6 5 0x98741) (.B 8 9 (.T 0 8 9) (.H 1461720263490)))) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B
 8 9 (.T 0 8 9) (.G 5 0x98632))))) (.G 5 0x76530))))))) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5
 0xa8741) (.G 5 0xa6530))) (.B 6 9 (.S 6 5 0x98741) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204737879927)) (.B 8 9
 (.T 5 8 9) (.G 5 0x98632))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G 5 0x96530)))) (.B 6 8 (.B 5 9 (.B 6 9 (.S 6 5 0x98741)
 (.B 5 10 (.B 6 10 (.S 6 5 0xa8741) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.S 6 5 0xa8741) (.G 5 0xa6530)))) (.B 6 9 (.S
 6 5 0x98741) (.G 5 0x96530))) (.B 7 8 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204737879927)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98632)) (.H
 204737879927))) (.H 1461814344004)))) (.G 5 0x76530))))))))))) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 5 6 (.T 1 5 6) (.B
 5 7 (.T 2 5 7) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.H 204737879909)) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G 5 0x96530)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5
 0x87530)) (.G 5 0x86530))) (.G 5 0x76530))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case68 : Valid 0x2004800c04c00902c40d2006 0x1e00d80340321a30f285283280f8 := ⟨tree68, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree69 : Tree 13 :=
 (.P 0xcba9875620413 0xcba9875620413)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case69 : Valid 0x8004800c0cc00900c40d2006 0x300340320230328328128078 := ⟨tree69, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree70 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case70 : Valid 0x2004804800c04c04900c42d2086 0xb00340320a30328328128078 := ⟨tree70, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree71 : Tree 13 :=
 (.P 0xcba9786543210 0xcba9786543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case71 : Valid 0x4004804800c04c04904c40d2086 0x200b00340320a30328328328078 := ⟨tree71, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree72 : Tree 13 :=
 (.P 0xcba9785620413 0xcba9785620413)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case72 : Valid 0x10004804800c14c04900c40d2086 0x600b00340320a30328728328078 := ⟨tree72, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree73 : Tree 13 :=
 (.P 0xcba9658742301 0xcba9658742301)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case73 : Valid 0x9004804800c04c0c900c40d2186 0x1600b00340321a30328728328078 := ⟨tree73, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree74 : Tree 13 :=
 (.S 1 5 0x96530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case74 : Valid 0x4008004804800c04c0c900c44d2086 0x1700b00340321a30328728328178 := ⟨tree74, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree75 : Tree 13 :=
 (.P 0xcba8796543210 0xcba7986543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case75 : Valid 0x8008004804800c04c0c908c40d2086 0x401700b00340321a30328728728178 := ⟨tree75, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree76 : Tree 13 :=
 (.P 0xcba8795620413 0xcba7985620413)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case76 : Valid 0x20008004804800c24c0c900c40d2086 0xc01700b00340321a30328f28728178 := ⟨tree76, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree77 : Tree 13 :=
 (.S 3 5 0x98741)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case77 : Valid 0x10008004804800c04c1c900c40d2086 0x2c01700b00340323a30328f28728178 := ⟨tree77, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree78 : Tree 13 :=
 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a5620413 0xcb7a985620413) (.B 3 10 (.S
 3 5 0xa8741) (.B 0 10 (.S 0 5 0xa9721) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.P 0xca987b5620413 0xc7ba985620413)
 (.B 3 11 (.S 3 5 0xb8741) (.B 0 11 (.S 0 5 0xb9721) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.P 0xba987c5620413 0x7cba985620413)
 (.B 3 12 (.S 3 5 0xc8741) (.B 0 12 (.S 0 5 0xc9721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 0 7
 9) (.B 8 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.B 9 10 (.T 8 9 10) (.G 5 0xa9721)) (.G 5 0xa8721)))
 (.G 5 0xa6530))) (.G 5 0x98721)))) (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 6 9 (.S 6 5 0x98741) (.B 7 9 (.T 0 7 9) (.B 8 9 (.B 5 10 (.B 6
 10 (.S 6 5 0xa8741) (.B 7 10 (.T 5 7 10) (.B 8 10 (.B 9 10 (.T 8 9 10) (.G 5 0xa9632)) (.G 5 0xa8721)))) (.B 6 10 (.S 6 5 0xa8741)
 (.G 5 0xa6530))) (.G 5 0x98721))))) (.B 7 8 (.T 3 7 8) (.B 5 9 (.P 0xcba8975620413 0xcba8975620413) (.B 6 9 (.P 0xcba8975620413 0xcba8975620413)
 (.B 7 9 (.T 0 7 9) (.B 8 9 (.B 5 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.B 9 10 (.T 8 9 10) (.G 5 0xa9721)) (.G 5 0xa8721))) (.B 6 10
 (.P 0xcba8975620413 0xcba8975620413) (.G 5 0xa6530))) (.G 5 0x98721)))))))) (.B 5 8 (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 0 7 9)
 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 624652890764)) (.G 5 0xa6530))))) (.B 7 8 (.T 3 7 8) (.B 6 9 (.B 7 9
 (.T 0 7 9) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 624652995739)) (.G 5 0xa6530)))) (.B 7 9 (.T 0 7 9) (.H 1044828479184)))))
 (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 6 10 (.B
 7 10 (.T 5 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 7 10 (.T 5 7 10) (.H 1044828479220))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G
 5 0xa8540)) (.G 5 0xa6530)))))) (.B 7 8 (.T 3 7 8) (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 5 7 10) (.B 9 10 (.T
 6 9 10) (.G 5 0xa9721))) (.B 7 10 (.T 5 7 10) (.H 1045440699216))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 624652995739)) (.G 5 0xa6530))))
 (.B 7 9 (.T 0 7 9) (.H 1044828479184))))))) (.B 6 7 (.P 0xcba8975620413 0xcba8975620413) (.B 5 8 (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 7
 9 (.T 0 7 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 624652890764)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 624652890764)) (.G 5 0xa6530)))))
 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.P 0xcba8975620413 0xcba8975620413) (.B 7 9 (.T 0 7 9) (.H 1044828479184))) (.B 6 9 (.B 7 9 (.T
 0 7 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 624652890764)) (.B 6 10 (.P 0xcba8975620413 0xcba8975620413) (.G 5 0xa6530)))) (.B 7 9 (.T
 0 7 9) (.H 1044828479184)))))) (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.P 0xcba8975620413 0xcba8975620413) (.B 7 9 (.T 0 7 9)
 (.B 5 10 (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 624652890764)) (.B 9 10 (.T 5 9 10) (.G 5 0xa9632))) (.B 6 10 (.P 0xcba8975620413 0xcba8975620413)
 (.G 5 0xa6530))))) (.B 7 9 (.T 0 7 9) (.H 1881699215724)))) (.B 7 8 (.T 3 7 8) (.B 6 9 (.P 0xcba8975620413 0xcba8975620413) (.B 7
 9 (.T 0 7 9) (.H 1044828479184))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case78 : Valid 0x2008004804800c04c0c900c40d2286 0x3c01700b00340323a31328f28728178 := ⟨tree78, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree79 : Tree 13 :=
 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a5620413 0xcb7a985620413) (.B 3 10 (.S
 3 5 0xa8741) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 11 (.S 3 5 0xb8741) (.B 0 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa9741) (.G
 5 0xa6530))) (.G 5 0x96530))) (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 7 10 (.T
 6 7 10) (.B 8 10 (.B 9 10 (.T 8 9 10) (.G 5 0xa9721)) (.G 5 0xa8540))) (.G 5 0xa6530))) (.G 5 0x98721))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 6 10 (.S 6 5 0xa9741) (.G 5 0xa6530))) (.G 5 0x96530))))) (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10
 (.S 5 5 0xa8721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5
 0xa9721) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.G 5 0xa6530))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98540)) (.G 5 0x96530)))
 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530))) (.B
 7 9 (.T 5 7 9) (.H 1044828479184))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530))
 (.G 5 0xa6530))) (.G 5 0x96530))))))) (.B 6 7 (.B 5 8 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B
 6 10 (.B 7 10 (.T 6 7 10) (.H 624652890747)) (.G 5 0xa6530)))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.S
 6 5 0xa9741) (.G 5 0xa6530))) (.G 5 0x96530)))) (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B 9 10 (.T 5 9 10)
 (.H 624652995739)) (.B 6 10 (.S 6 5 0xa9741) (.G 5 0xa6530)))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T
 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1881699215742)) (.G 5 0xa6530)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1881699215724))
 (.G 5 0x96530))))) (.B 5 8 (.B 6 8 (.B 5 9 (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1881864253478))
 (.G 5 0xa6530)))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 204975553668))) (.G 5 0x96530))) (.B
 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530))) (.B 8
 9 (.T 5 8 9) (.H 1044828584142))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530))
 (.G 5 0xa6530))) (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H
 625265215770)) (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530)))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5
 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.G 5 0xa6530)))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98540))
 (.G 5 0x96530)))) (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba941) (.G 5
 0xb6530))) (.B 9 10 (.T 5 9 10) (.H 1461414252646))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530))) (.B 7 9 (.B
 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 7 10 (.B 9 10 (.T 7 9 10) (.H 204738194855))
 (.H 1881699215742))) (.H 1044828479184))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G
 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case79 : Valid 0x8004804800c04c0c900c40d2086 0x3e01700b00340323a31328f28728378 := ⟨tree79, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree80 : Tree 13 :=
 (.B 0 8 (.P 0xcba9875620413 0xcba9875620413) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8795620413
 0xcba7985620413) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8975620413 0xcba8975620413) (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a5620413 0xcb7a985620413) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.P 0xcb98a75620413 0xcb8a975620413) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.P 0xca987b5620413 0xc7ba985620413)
 (.B 3 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 0 11 (.P 0xca98b75620413 0xc8ba975620413) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 4 12 (.P 0xba987c5620413 0x7cba985620413) (.B 3 12 (.P 0xba98c76543210 0x8cba976543210) (.B 0 12 (.P 0xba98c75620413 0x8cba975620413)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5
 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5
 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))) (.B 6 7 (.P 0xcba9875620413 0xcba9875620413) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10
 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530))) (.B 8 9 (.T 5 8 9) (.H 1461414147652))) (.B 6 9 (.P 0xcba9875620413 0xcba9875620413)
 (.G 5 0x96530))) (.B 7 8 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B 6 9 (.B 7 9
 (.B 8 9 (.T 7 8 9) (.H 204738089861)) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 7 10 (.P 0xcb89a75620413 0xcb89a75620413)
 (.H 1882311435774)) (.G 5 0xa6530)))) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 7 9 (.P 0xcba8976543210
 0xcba8976543210) (.H 1044216259170))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.P 0xcb8a975620413 0xcb98a75620413)
 (.G 5 0xa6530))) (.G 5 0x96530))))) (.B 6 8 (.P 0xcba9875620413 0xcba9875620413) (.G 5 0x86530)))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case80 : Valid 0x4804800c04c04900c40d2086 0x1e00b00340321a30b28728328078 := ⟨tree80, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree81 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case81 : Valid 0x2004004800c04c04900c42d2006 0xb80340320a303283281280f8 := ⟨tree81, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree82 : Tree 13 :=
 (.P 0xcba9786543210 0xcba9786543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case82 : Valid 0x4004004800c04c04904c40d2006 0x200b80340320a303283283280f8 := ⟨tree82, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree83 : Tree 13 :=
 (.P 0xcba9785620413 0xcba9785620413)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case83 : Valid 0x10004004800c14c04900c40d2006 0x600b80340320a303287283280f8 := ⟨tree83, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree84 : Tree 13 :=
 (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8795620413
 0xcba7985620413) (.B 3 9 (.S 3 5 0x98741) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10
 (.P 0xcb987a5620413 0xcb7a985620413) (.B 3 10 (.S 3 5 0xa8741) (.B 0 10 (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.P
 0xca987b5620413 0xc7ba985620413) (.B 3 11 (.S 3 5 0xb8741) (.B 0 11 (.S 0 5 0xba921) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 4 12 (.P 0xba987c5620413 0x7cba985620413) (.B 3 12 (.S 3 5 0xc8741) (.B 0 12 (.S 0 5 0xca921) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B
 6 7 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 9 10 (.T 0 9 10) (.H 624652995739))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 9 10 (.T
 0 9 10) (.H 624652995739))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 5 8 (.B 5
 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 5 11 (.S 5 5 0xb8721) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530)))
 (.B 9 10 (.T 0 9 10) (.H 1461720368484)))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))
 (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.P 0xcb87a95620413 0xcb87a95620413) (.B 7 9 (.T 5 7 9) (.B 6 10 (.B 8 10 (.T 6 8 10)
 (.H 624652890764)) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632))))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 9 10 (.T 0 9 10) (.H 625265215770))) (.B
 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 7 8 (.T 3 7 8) (.H 204874039590))))) (.B 5
 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))))))))))) (.B 3 11 (.S 3 5 0xb8741) (.B 0 11 (.P 0xcab9876543210
 0xcab9876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 3 7 8) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 7 10 (.T 6
 7 10) (.H 1881252033122)) (.G 5 0xa6530)))) (.B 7 8 (.T 3 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1881184009322)) (.B 6 10 (.B 7 10
 (.T 6 7 10) (.H 205009565226)) (.G 5 0xa6530))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.B 5 9
 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 5 11 (.S 5 5 0xb8721) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530)))
 (.G 5 0xa6530))) (.B 7 9 (.B 5 10 (.S 5 5 0xa8721) (.B 7 10 (.B 9 10 (.T 7 9 10) (.H 1461720263526)) (.H 1881252033122))) (.H 1044828479184))))))
 (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1881184009322)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.G 5
 0xa6530)))) (.B 7 8 (.T 3 7 8) (.H 204874039590))))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))))))))))
 (.B 3 10 (.S 3 5 0xa8741) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 3
 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1881218020898)) (.G 5 0x96530)))) (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9
 (.T 5 7 9) (.H 1881184008998)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204975553002)) (.G 5 0x96530))))) (.B 5 8 (.B 5 9 (.S 5 5 0x98721)
 (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.B 7 8
 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1881184008998)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98540)) (.G 5 0x96530)))) (.B 7 8 (.T
 3 7 8) (.H 204874039590))))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540)))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case84 : Valid 0x8004004800c04c0c900c40d2006 0x1600b80340321a303287283280f8 := ⟨tree84, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree85 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8795620413 0xcba7985620413) (.B 3
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba7985620413 0xcba8795620413) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 4 10 (.P 0xcb987a5620413 0xcb7a985620413) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb97a85620413
 0xcb8a795620413) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.P 0xca987b5620413 0xc7ba985620413) (.B 3 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 0 11 (.P 0xca97b85620413 0xc8ba795620413) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.P 0xba987c5620413
 0x7cba985620413) (.B 3 12 (.P 0xba98c76543210 0x8cba976543210) (.B 0 12 (.P 0xba97c85620413 0x8cba795620413) (.B 5 6 (.T 1 5 6) (.B
 5 7 (.B 6 7 (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1881252033446)) (.G 5 0xa6530))))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 204975553650))) (.G 5 0x96530))) (.B 5 8 (.B 5 9 (.S
 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B
 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 5 11 (.S 5 5 0xb9721) (.B 6 11 (.S 6 5 0xba841) (.G 5 0xb6530))) (.G 5 0xa6530)))
 (.B 6 9 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0x96530))) (.B 7 8 (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 5 10 (.S 5 5 0xa9721) (.B 7
 10 (.B 8 10 (.T 7 8 10) (.H 1461720158550)) (.H 1881252033446)))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1461720158532)) (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.H 204975553650)))) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855))
 (.G 5 0xa6530))) (.B 7 9 (.T 5 7 9) (.H 1044216259170))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10
 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))))) (.B 6 7 (.B 6 8 (.P 0xcba9785620413 0xcba9785620413) (.B 7 8 (.B
 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B 6 10 (.S 6 5 0xa9741) (.B 7 10 (.B 8 10 (.T 7 8 10) (.G 5 0xa8632)) (.B 9 10 (.T 5 9
 10) (.G 5 0xa9721)))) (.B 6 10 (.S 6 5 0xa9741) (.G 5 0xa6530)))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10
 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540))
 (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B 9 10 (.T 5 9 10) (.H 624652995739)) (.B 6 10 (.S 6 5 0xa9741) (.G
 5 0xa6530)))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 6 10 (.B 7 10 (.T
 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))))) (.B 5 8 (.P 0xcba9785620413
 0xcba9785620413) (.B 6 8 (.P 0xcba9785620413 0xcba9785620413) (.B 7 8 (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 5 10 (.B 7 10
 (.B 8 10 (.T 7 8 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.B 9 10 (.T 5 9 10) (.H 625877540725))) (.B 7 10 (.B 8 10 (.T 7 8 10)
 (.H 1461720158550)) (.G 5 0xa7540)))) (.B 8 9 (.P 0xcba9785620413 0xcba9785620413) (.B 5 10 (.B 6 10 (.B 7 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.H 624652995705)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.G 5 0xa8632)) (.H 204873934668))) (.B 6 10 (.P 0xcba9785620413
 0xcba9785620413) (.G 5 0xa6530))))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98632)) (.H 204873934650))) (.B 6 9 (.P 0xcba9785620413 0xcba9785620413)
 (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 6 10 (.B 5 11 (.S 5 5 0xba921) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530)))
 (.B 9 10 (.T 5 9 10) (.H 1461414252646))) (.B 6 10 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0xa6530))) (.B 5 10 (.B 9 10 (.T 5
 9 10) (.H 625265215770)) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530)))) (.B 8 9 (.P 0xcba9785620413 0xcba9785620413)
 (.G 5 0x98721))) (.B 7 9 (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.B 7 10 (.B
 9 10 (.T 7 9 10) (.H 204738194855)) (.G 5 0xa7540))) (.H 204873934650))) (.B 6 9 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0x96530)))))))))))))))))))))))))))
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8795620413 0xcba7985620413) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 9 10
 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8
 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.S 6 5 0x98741) (.B 8 9 (.T
 5 8 9) (.H 1461414147652))) (.B 6 9 (.S 6 5 0x98741) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8
 9 (.T 5 8 9) (.G 5 0x98630))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540))
 (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.S 6 5 0xa9841) (.G 5 0xa6530))) (.B 8 9 (.T
 5 8 9) (.H 1461414147652))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 7 8 (.B 5 9 (.B 6 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204738089861)) (.G 5 0x97540))) (.H 204873934632)))
 (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case85 : Valid 0x4004800c04c04900c40d2006 0x1e00b80340321a30b287283280f8 := ⟨tree85, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree86 : Tree 13 :=
 (.B 0 7 (.P 0xcba9875620413 0xcba9875620413) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9785620413
 0xcba9785620413) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.P 0xcba9785620413 0xcba9785620413) (.B 1 9 (.S 1 5 0x96530)
 (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8795620413 0xcba7985620413) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 0 9 (.P 0xcba8795620413 0xcba7985620413) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a5620413 0xcb7a985620413)
 (.B 3 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 0 10 (.P 0xcb987a5620413 0xcb7a985620413) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.P 0xca987b5620413 0xc7ba985620413) (.B 3 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 0 11 (.P 0xca987b5620413 0xc7ba985620413)
 (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.P 0xba987c5620413 0x7cba985620413) (.B 3 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 0 12 (.P 0xba987c5620413 0x7cba985620413) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9
 (.S 6 5 0x98741) (.G 5 0x96530))) (.B 7 8 (.T 5 7 8) (.H 1461414042658))) (.B 6 8 (.P 0xcba9875620413 0xcba9875620413) (.G 5 0x86530)))
 (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.P 0xcba7985620413 0xcba8795620413) (.G 5 0x96530))) (.G 5 0x86530)))) (.B 6 7 (.P 0xcba9875620413 0xcba9875620413) (.G
 5 0x76530)))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case86 : Valid 0x4800c04c00900c40d2006 0xf00340320a30728328128078 := ⟨tree86, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree87 : Tree 13 :=
 (.T 1 3 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case87 : Valid 0x2800c00c02900c40d2006 0x500320630128128028038 := ⟨tree87, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree88 : Tree 13 :=
 (.T 0 1 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case88 : Valid 0xc00c00c00900c40d2046 0x700320630328128028038 := ⟨tree88, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree89 : Tree 13 :=
 (.S 1 5 0x76530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case89 : Valid 0x1000800c00c00900c41d2006 0x740320630328128028078 := ⟨tree89, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree90 : Tree 13 :=
 (.B 4 7 (.T 2 4 7) (.B 3 7 (.P 0xcba9867534120 0xcba9867534120) (.B 0 7 (.T 0 2 7) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.S 2 5 0x87540)
 (.B 4 8 (.B 3 8 (.T 3 4 8) (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x97540) (.B 4 9 (.B 3 9 (.T 3 4 9) (.B 0 9 (.P 0xcba7659831402
 0xcba6598724031) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204903550520)) (.H 204869538620)) (.G
 5 0x76530)))))) (.B 3 9 (.B 0 9 (.P 0xcba7659831402 0xcba6598724031) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 9 (.B 7
 9 (.T 6 7 9) (.H 204907527942)) (.H 204873516042)) (.G 5 0x76530))))) (.B 0 9 (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3
 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 10 (.B 7 10
 (.T 6 7 10) (.H 204737879945)) (.H 204737774970)) (.G 5 0x76530))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 9 (.B
 7 9 (.T 6 7 9) (.H 204737879927)) (.H 204737774952)) (.G 5 0x76530))))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 8
 (.B 7 8 (.T 6 7 8) (.H 204903550502)) (.H 204869538602)) (.G 5 0x76530)))))) (.B 3 8 (.P 0xcba9867534120 0xcba9867534120) (.B 0 8
 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8967534120 0xcba8967534120) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb98a67534120 0xcb8a967534120) (.B 0 10 (.S 0 5 0xa9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 10 (.B
 7 10 (.T 6 7 10) (.H 204737879945)) (.H 204737774970)) (.G 5 0x76530))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6 9
 (.B 7 9 (.T 6 7 9) (.H 204737879927)) (.H 204737774952)) (.G 5 0x76530))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.B 6
 8 (.B 7 8 (.T 6 7 8) (.H 204737879909)) (.H 204737774934)) (.G 5 0x76530))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case90 : Valid 0x2000800c00c00902c40d2006 0x100740320630328128128078 := ⟨tree90, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree91 : Tree 13 :=
 (.T 3 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case91 : Valid 0xc000800c08c04900c40d2006 0x300740320630328328128078 := ⟨tree91, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree92 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case92 : Valid 0x2008800800c08c00900c42d2086 0x700740320630728328128078 := ⟨tree92, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree93 : Tree 13 :=
 (.P 0xcba9786543210 0xcba9786543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case93 : Valid 0x4008800800c08c00904c40d2086 0x200700740320630728328328078 := ⟨tree93, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree94 : Tree 13 :=
 (.B 3 8 (.T 3 4 8) (.B 0 8 (.P 0xcba9658731402 0xcba9658724031) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 4 9 (.S 4 5 0x98732) (.B 3 9 (.B 0 9 (.P 0xcba8659731402 0xcba6958724031) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.B 0 10 (.P 0xcb9865a731402 0xcb6a958724031) (.B 1 11 (.S 1 5 0xb6530) (.B 2
 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 5 0xb8732) (.B 0 11 (.P 0xca9658b731402 0xc6ba759824031) (.B 1 12 (.S 1 5
 0xc6530) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.S 4 5 0xc8732) (.B 0 12 (.P 0xba9658c731402 0x6cba759824031) (.B
 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 5 10 (.S 5 5 0xa8721) (.B 9 10 (.T 3 9 10) (.G 5 0xa9540))))
 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014)))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.G 5 0x86530))) (.B 5 8 (.P 0xcba9658713042 0xcba9658713042)
 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014)))
 (.B 6 9 (.B 7 9 (.P 0xcba9658713042 0xcba9658713042) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.G 5 0x86530)))) (.B
 6 7 (.B 5 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9821) (.H
 204873517014))) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 3 9 10) (.G 5 0xa9540))))) (.B 6 8 (.B 7 8 (.T 4 7 8)
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T
 3 9 10) (.G 5 0xa9640))) (.H 204873517014)))) (.G 5 0x86530))) (.B 5 8 (.P 0xcba9658713042 0xcba9658713042) (.B 7 8 (.T 4 7 8) (.H
 1461720053538))))))))))))))) (.B 0 10 (.P 0xcb9658a731402 0xcb6a759824031) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210
 0xc7ba986543210) (.B 4 11 (.S 4 5 0xb8732) (.B 0 11 (.P 0xca9658b731402 0xc6ba759824031) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xba987c6543210
 0x7cba986543210) (.B 4 12 (.S 4 5 0xc8732) (.B 0 12 (.P 0xba9658c731402 0x6cba759824031) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5
 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540))))
 (.B 5 10 (.S 5 5 0xa8721) (.H 204869539574))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G
 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540))))
 (.G 5 0x86530))) (.B 5 8 (.P 0xcba9658713042 0xcba9658713042) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8
 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 6 9 (.B 7 9 (.P 0xcba9658713042 0xcba9658713042)
 (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.G 5 0x86530)))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6
 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9821) (.H 204873517014))) (.B 6 9 (.B 7 9 (.T 6 7 9)
 (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.H 204869539574)) (.B
 6 10 (.B 7 10 (.T 6 7 10) (.H 1043678972828)) (.H 204802031300))))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B
 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.H 204737774971))) (.G 5 0x86530))) (.B 5 8 (.P 0xcba9658713042 0xcba9658713042) (.B 7 8 (.T 4
 7 8) (.H 1461720053538)))))))))))))))))))) (.B 0 9 (.P 0xcba6589731402 0xcba6759824031) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 4 10 (.S 4 5 0xa8732) (.B 0 10 (.P 0xcb9658a731402 0xcb6a759824031) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210
 0xc7ba986543210) (.B 4 11 (.S 4 5 0xb8732) (.B 0 11 (.P 0xca9658b731402 0xc6ba759824031) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xba987c6543210
 0x7cba986543210) (.B 4 12 (.S 4 5 0xc8732) (.B 0 12 (.P 0xba9658c731402 0x6cba759824031) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5
 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530))))
 (.B 5 9 (.S 5 5 0x98721) (.H 204869539250))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G
 5 0x98721))) (.H 204737774953)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530)))) (.G 5 0x86530))) (.B 5 8 (.P 0xcba9658713042
 0xcba9658713042) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.H 204737774953))
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530)))) (.G 5 0x86530)))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8 9) (.H 205583794658))) (.B 6 9 (.B 7 9 (.T 6 7 9)
 (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.T 4 7 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1043678972504)) (.H 1461821253624))))
 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.H 204737774953))) (.G 5 0x86530))) (.B
 5 8 (.P 0xcba9658713042 0xcba9658713042) (.B 7 8 (.T 4 7 8) (.H 1461720053538)))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case94 : Valid 0x10008800800c18c00900c40d2086 0x600700740320630728728328078 := ⟨tree94, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree95 : Tree 13 :=
 (.P 0xcba9658731402 0xcba9658724031)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case95 : Valid 0x9008800800c08c08900c40d2186 0x1600700740321630728728328078 := ⟨tree95, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree96 : Tree 13 :=
 (.S 1 5 0x96530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case96 : Valid 0x4008008800800c08c08900c44d2086 0x1700700740321630728728328178 := ⟨tree96, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree97 : Tree 13 :=
 (.P 0xcba8796543210 0xcba7986543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case97 : Valid 0x8008008800800c08c08908c40d2086 0x401700700740321630728728728178 := ⟨tree97, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree98 : Tree 13 :=
 (.P 0xcba8976543210 0xcba8976543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case98 : Valid 0x20008008800800c28c08900c40d2086 0xc01700700740321630728f28728178 := ⟨tree98, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree99 : Tree 13 :=
 (.B 0 9 (.P 0xcba8659731402 0xcba6958724031) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.S 3 5 0xa9841) (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 5 7 8)
 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 6 10 (.B 7 10 (.T 0 7 10) (.B 8 10 (.T
 6 8 10) (.G 5 0xa8721))) (.B 7 10 (.T 0 7 10) (.G 5 0xa7632)))) (.B 5 9 (.S 5 5 0x98721) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540))))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 5 10 (.S 5 5 0xa9821)
 (.B 6 10 (.B 7 10 (.T 0 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 7 10 (.T 0 7 10) (.H 1461720368448)))) (.B 6 9 (.B 7 9 (.T
 6 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8
 9) (.G 5 0x98640))) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.B 5 8
 (.B 8 9 (.T 3 8 9) (.B 5 10 (.B 7 10 (.T 0 7 10) (.B 8 10 (.T 5 8 10) (.H 625596761024))) (.B 7 10 (.T 0 7 10) (.H 1461720053574))))
 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 5 8 (.B 6 8 (.B
 7 8 (.T 5 7 8) (.B 7 9 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 7 10 (.S 7 5 0xa9540) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.G 5 0xa6530)))
 (.B 8 9 (.T 3 8 9) (.G 5 0x98721)))) (.B 5 9 (.S 5 5 0x98721) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B
 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9)
 (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9821) (.H 204873517014))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.G
 5 0x96540)))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98640))) (.H 204873516672))) (.B 5
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.B 5 8 (.B 6 8 (.B 7 8 (.B 7 9 (.B 8 9 (.T 3 8 9) (.B
 5 10 (.B 7 10 (.S 7 5 0xa9840) (.B 8 10 (.T 5 8 10) (.H 625596761024))) (.B 7 10 (.S 7 5 0xa9840) (.H 1461720053574)))) (.B 8 9 (.T
 3 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 625562749124)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 205009564596)) (.G 5 0xa6530))))) (.B 5
 9 (.B 6 9 (.B 7 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9821) (.H 204873517014)))
 (.B 8 9 (.T 3 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.H 1881830241578)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 205009564596)) (.G 5 0xa6530))))))
 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98640))) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case99 : Valid 0x10008008800800c08c18900c40d2086 0x2c01700700740323630728f28728178 := ⟨tree99, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree100 : Tree 13 :=
 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb865a9731402 0xcb76a59824031) (.B
 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T
 5 7 8) (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 7
 10 (.T 6 7 10) (.H 1043712985052)) (.G 5 0xa6530)))))) (.B 5 10 (.S 5 5 0xa8721) (.H 204873516996))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B
 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1043712985052)) (.B
 6 10 (.B 7 10 (.T 6 7 10) (.H 1043712985052)) (.G 5 0xa6530)))))) (.G 5 0x86540))) (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 6 9 (.B
 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.G 5 0x97632)))) (.B 5 10 (.S 5 5 0xa8721) (.H 204873516996)))
 (.B 6 8 (.B 7 8 (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.B 7 10 (.S 7 5 0xa8540) (.H 1043705030244)))) (.B 7 9 (.T 0 7 9)
 (.G 5 0x97632))) (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.G 5 0x97632)))) (.G 5 0x86540))))
 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 9 (.B 7 9 (.T 0 7
 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.H 1461720263472))))) (.B 7 8 (.B 7 9 (.T 0 7 9) (.B 5 10 (.B 6 10 (.B
 7 10 (.T 6 7 10) (.B 8 10 (.T 5 8 10) (.H 1043739042144))) (.B 7 10 (.S 7 5 0xa8640) (.H 1043746996952))) (.H 204873516996))) (.B
 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 5 8 10) (.G 5 0xa8721))) (.B 8 10 (.T 5 8 10) (.G 5 0xa8640))) (.H 204873516996))))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 0 7 9) (.B 6 10 (.B 7 10 (.T
 6 7 10) (.H 1043712985052)) (.H 204802031299))))) (.G 5 0x86540))) (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B
 8 10 (.T 6 8 10) (.H 205009564596)) (.G 5 0xa6530))) (.B 7 9 (.T 0 7 9) (.H 1461720053556))) (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.H
 204873516996)) (.B 7 9 (.T 0 7 9) (.H 1461720053556)))) (.B 6 8 (.B 6 9 (.B 7 9 (.T 0 7 9) (.B 8 9 (.T 6 8 9) (.B 6 10 (.B 8 10 (.T
 6 8 10) (.H 625562749124)) (.H 204802031299)))) (.B 7 9 (.T 0 7 9) (.G 5 0x97632))) (.G 5 0x86540))))))))))) (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8
 10 (.T 6 8 10) (.H 205009564596)) (.G 5 0xa6530))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204975552372)) (.G 5 0x96530))) (.B 5 9 (.B 5 10
 (.S 5 5 0xa9821) (.H 204873516996)) (.H 204873516672))) (.B 6 8 (.B 5 9 (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.B 6 10 (.B 8 10 (.T
 6 8 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.H 204802031299)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.G 5 0xa6530))))
 (.H 204802031281)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98540)) (.G 5 0x96530))) (.G 5 0x86540))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case100 : Valid 0x8008800800c08c08900c40d2086 0x3c01700700740323631728f28728178 := ⟨tree100, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree101 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba6598731402 0xcba7659824031) (.B 3
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 4 10 (.P 0xcb965a8731402 0xcb7a659824031) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa8721) (.B 5 6 (.T
 1 5 6) (.B 5 7 (.B 6 7 (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9
 (.T 5 7 9) (.H 1043712984404))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.T 0 7
 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1043678972504)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1043678972504)) (.G 5 0x96530))))) (.B 6 8 (.B 7
 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7 9) (.G 5 0x97632))) (.B 6 9 (.B
 8 9 (.T 6 8 9) (.H 1043468089391)) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.G 5 0x87632)))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 0 7
 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8 9) (.H 1044325204112))) (.B 6 9 (.B 7 9
 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1043678972504))
 (.B 8 9 (.T 5 8 9) (.G 5 0x98632))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1043678972504)) (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.T 0 7 8)
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B
 7 10 (.S 7 5 0xa9640) (.H 1043746996628))) (.H 204737774955)) (.H 1043712984404)))) (.B 7 8 (.T 0 7 8) (.H 1461720158496)))) (.B
 5 8 (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 8 9 (.T 5 8 9) (.H 1043468089391)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 1043468089391)) (.G
 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.G 5 0x87632))) (.B 7 8 (.T 0 7 8) (.H 1461720053538)))))))))))))))) (.B 1 9 (.S 1 5 0x96530) (.B
 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9
 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 5 9 (.S 5 5 0x98721) (.H 204737774936))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B
 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 7 8 (.T 5 7 8) (.G 5 0x87632))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530)))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8 9) (.H 205350309892))) (.B 6 9 (.B 7 9 (.T 6 7 9)
 (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 7 9 (.S 7
 5 0x98640) (.H 1461855265524))) (.H 204737774936)) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.H 1461821253624)) (.H 204737774936))))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1462944493620)) (.G 5 0x96530))))
 (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 7 8 (.B 5 9 (.B 7 9 (.B 5 10 (.S 5 5 0xa9821) (.B 7 10 (.S 7 5 0xa9840) (.H 1461720053574)))
 (.B 8 9 (.T 5 8 9) (.H 1043468194349))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.B 7 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8 9) (.H 205350309892))) (.B 6 9 (.B 8 9 (.T 6
 8 9) (.H 204738089861)) (.G 5 0x96530)))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630)))
 (.H 204737774936))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530)))
 (.G 5 0x86530))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case101 : Valid 0x8800800c08c00900c40d2086 0x1e00700740321630f28728328078 := ⟨tree101, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree102 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case102 : Valid 0x2008000800c08c00900c42d2006 0x7807403206307283281280f8 := ⟨tree102, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree103 : Tree 13 :=
 (.P 0xcba9786543210 0xcba9786543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case103 : Valid 0x4008000800c08c00904c40d2006 0x2007807403206307283283280f8 := ⟨tree103, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree104 : Tree 13 :=
 (.B 3 8 (.T 3 4 8) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 4 9 (.S 4 5 0x98732) (.B 3 9 (.B 0 9 (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.P 0xcb8765a924031 0xcb65a98731402) (.B 0 10 (.B 4 11
 (.S 4 5 0xb8732) (.B 3 11 (.P 0xc8765ba942301 0xc765ba9842301) (.B 0 11 (.S 0 5 0xba921) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5
 8 (.B 5 11 (.S 5 5 0xb8721) (.B 6 11 (.B 7 11 (.T 6 7 11) (.H 205039599380)) (.G 5 0xb6530))) (.B 7 8 (.T 4 7 8) (.B 5 11 (.B 7 11
 (.T 5 7 11) (.H 1462425519424)) (.B 6 11 (.B 7 11 (.T 6 7 11) (.H 205039599380)) (.G 5 0xb6530))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T
 4 7 8) (.G 5 0x87530)))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H
 205005587156)) (.G 5 0xa6530))) (.B 7 8 (.T 4 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1462425519100)) (.B 6 10 (.B 7 10 (.T 6 7 10)
 (.H 205005587156)) (.G 5 0xa6530))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H
 204869538908))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87530)))))))) (.B 1 10 (.S 1 5 0xa6530) (.B
 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.S 4 5 0xa8732) (.B 3 10 (.B 0 10 (.P 0xcb87659a24031 0xcb56a98731402) (.B 5
 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6
 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 7 8 (.T 4 7 8) (.H 1461414042658))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204873517014))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9
 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4
 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87530)))))) (.B
 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T
 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 7 8 (.T 4 7 8) (.H 1461414042658))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B
 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7 9) (.B 8 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 7 10 (.T 6 7
 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 8 10 (.B 9 10 (.T 8 9 10) (.H 1882477623710)) (.H 1043339576756)))) (.G 5 0x98721))))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T
 4 7 8) (.G 5 0x87530)))))))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.S 4 5 0xa8732)
 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 4 7 8) (.B
 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 7 8 (.T 4 7 8) (.H 1461414042658))) (.B 6 8 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 6 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7 9) (.H 1043712984404))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6
 8 9) (.G 5 0x98721))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.G 5 0x86530))) (.B
 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87530))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 10 (.S 5 5 0xa8721) (.B 6
 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530))) (.B 7 8 (.T 4 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1462425519100))
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8
 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87530))))))))))
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530)))
 (.B 7 8 (.T 4 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1462425518776)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530)))))
 (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87630))) (.H 204869538908))) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 4 7 8) (.G 5 0x87530))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case104 : Valid 0x10008000800c18c00900c40d2006 0x6007807403206307287283280f8 := ⟨tree104, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree105 : Tree 13 :=
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba7659824031
 0xcba6598731402) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb65a79842301 0xcb8657a942301)
 (.B 3 10 (.P 0xcb765a9842301 0xcb765a9842301) (.B 0 10 (.S 0 5 0xa9821) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.P 0xca65b79842301 0xc8b657a942301) (.B 3 11 (.P 0xca765b9842301 0xc7b65a9842301) (.B 0 11 (.S 0 5 0xb9821) (.B 5 6 (.T
 1 5 6) (.B 5 7 (.B 6 7 (.B 5 10 (.B 5 11 (.S 5 5 0xba721) (.B 6 11 (.B 7 11 (.T 6 7 11) (.H 205039599380)) (.G 5 0xb6530))) (.B 6
 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530))) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1461413937736)) (.H 204869539556)))
 (.B 6 7 (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 5 11 (.B 6 11 (.B 7 11 (.T 6 7 11) (.B 10 11 (.T 5 10 11) (.G 5 0xba721))) (.H
 204737774988)) (.B 6 11 (.B 7 11 (.T 6 7 11) (.G 5 0xb7530)) (.G 5 0xb6530)))) (.H 204737774970)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G
 5 0xa7530)) (.G 5 0xa6530))) (.G 5 0x76530)))))))))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9765a824031 0xcb6a598731402) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530)))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530))) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1461413937718)) (.H 204869539232)))
 (.B 6 7 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9721))) (.H 204737774970))
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530)))) (.H 204737774952)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G
 5 0x96530))) (.G 5 0x76530))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case105 : Valid 0x9008000800c08c08900c40d2106 0x16007807403216307287283280f8 := ⟨tree105, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree106 : Tree 13 :=
 (.S 1 5 0x96530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case106 : Valid 0x4008008000800c08c08900c44d2006 0x17007807403216307287283281f8 := ⟨tree106, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree107 : Tree 13 :=
 (.P 0xcba8796543210 0xcba7986543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case107 : Valid 0x8008008000800c08c08908c40d2006 0x4017007807403216307287287281f8 := ⟨tree107, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree108 : Tree 13 :=
 (.P 0xcba8976543210 0xcba8976543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case108 : Valid 0x20008008000800c28c08900c40d2006 0xc01700780740321630728f287281f8 := ⟨tree108, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree109 : Tree 13 :=
 (.B 0 9 (.P 0xcba7658924031 0xcba5698731402) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.S 3 5 0xa9841) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 5 9
 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.B 8 9 (.T 3 8
 9) (.B 6 10 (.B 8 10 (.T 6 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821))) (.B 7 10 (.B 9 10 (.T 7 9 10) (.H 625265215770)) (.G 5 0xa7632))))
 (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.G 5 0x96540)))) (.B 5 9 (.S 5 5 0x98721) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 3 8 9) (.G 5 0x98540))))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 7 9 (.B 8 9 (.T 3 8 9) (.B 5 10 (.S
 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 7 10 (.B 9 10 (.T 7 9 10) (.H 625265215770))
 (.H 1461720368448))))) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721))) (.G 5 0x96540))))
 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98640))) (.H 204873516672))) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540)))) (.G 5 0x76530)))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case109 : Valid 0x10008008000800c08c18900c40d2006 0x2c01700780740323630728f287281f8 := ⟨tree109, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree110 : Tree 13 :=
 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P
 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.B 5 6 (.T 1 5
 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 9 10 (.T 0 9 10) (.H 1043339681731)))
 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9
 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1043712985052)) (.B 9
 10 (.T 0 9 10) (.G 5 0xa9632))))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.G 5 0x86540))) (.B 5 8 (.B 5 11 (.S 5 5 0xb8721) (.H 204869539880)) (.B 6 8 (.B 7 8 (.B
 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 625562749124)) (.H 1461787241760)))) (.B 7 9
 (.T 5 7 9) (.G 5 0x97632))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 8 10 (.T 6 8 10)
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9821))) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1881865298720)) (.G 5 0xa7632))))) (.B 7 9 (.B 8 9 (.T 7
 8 9) (.H 1881831286496)) (.G 5 0x97632)))) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7
 9) (.G 5 0x97632))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 9 10 (.T 0 9 10) (.H 625265215770))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.G 5 0x86540)))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T
 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 9 10 (.T 0 9 10)
 (.G 5 0xa9632)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B
 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 7 8 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.B 7 10 (.B 8 10 (.T 7 8 10)
 (.H 625562749124)) (.H 1043705030244)))) (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T
 0 9 10) (.H 626208980732))) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 1044828584196)) (.H 1461720368448)))))) (.B 6 9 (.B 7 9 (.T 6 7 9)
 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 0 9 10) (.G 5 0xa9721))) (.B 7 10 (.B 8
 10 (.T 7 8 10) (.H 1881865403678)) (.H 1043746996952))))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1881831391454)) (.H 1461720263472)))) (.B
 5 9 (.B 8 9 (.T 5 8 9) (.B 9 10 (.T 0 9 10) (.H 625265215770))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 9 10 (.T 0 9 10) (.H 1043339681731)))
 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632))))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6 9 (.B 7
 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 9 10 (.T
 0 9 10) (.G 5 0xa9632))))) (.G 5 0x86540))) (.G 5 0x76530)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 10 (.S 5 5 0xa8721)
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 10 (.B 6 10 (.B 7 10 (.T 5 7 10)
 (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.H 204802031299)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530)))) (.G 5
 0x86540))) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1461413937736)) (.H 204869539556))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5
 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 5 8 10) (.G 5 0xa8721))) (.H 204737774970)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530))
 (.G 5 0xa6530)))) (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.H 204873516996)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B 6 10 (.B 7
 10 (.T 6 7 10) (.B 8 10 (.T 5 8 10) (.H 1043739042144))) (.H 204737774970)) (.H 204873516996))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1881831391454))
 (.H 1461720263472)))) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 5 8 10) (.G 5 0xa8721))) (.H 204737774970)) (.H 204873516996))))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.H 204737774970))) (.G 5 0x86540)))
 (.G 5 0x76530)))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case110 : Valid 0x2008008000800c08c08900c40d2206 0x3c01700780740323631728f287281f8 := ⟨tree110, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree111 : Tree 13 :=
 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B
 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B
 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.H 204802031281)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5
 0x96530)))) (.G 5 0x86540))) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1461413937718)) (.H 204869539232))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T
 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.H 204737774952)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5
 0x97530)) (.G 5 0x96530)))) (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.H 204873516996)) (.H 204873516672))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B
 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.H 204737774952))) (.G 5 0x86540))) (.G 5 0x76530))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case111 : Valid 0x8008000800c08c08900c40d2006 0x3e01700780740323631728f287283f8 := ⟨tree111, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree112 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.S 0 5 0xa9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0
 8 9) (.G 5 0x98721))) (.B 8 9 (.T 0 8 9) (.H 1044325204112)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T
 0 8 9) (.G 5 0x98721))) (.B 8 9 (.T 0 8 9) (.H 1044325204112)))) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9)
 (.G 5 0x98632))))) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1461413937736)) (.H 204869539556))) (.B 6 7 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6
 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.G 5 0x98721))) (.B 8 9 (.T 0 8 9) (.H 1044325204112)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B
 8 9 (.T 0 8 9) (.H 1044080414363))) (.B 8 9 (.T 0 8 9) (.G 5 0x98632)))) (.G 5 0x76530))))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10
 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 7
 10 (.T 6 7 10) (.H 205005587156)) (.G 5 0xa6530))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530))) (.B 5 9 (.B 7 9
 (.T 5 7 9) (.H 1461413937718)) (.H 204869539232))) (.B 6 7 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7
 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9721))) (.H 204737774970)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7530)) (.G 5 0xa6530)))) (.H
 204737774952)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G 5 0x96530))) (.G 5 0x76530)))))))))))))) (.B 1 9 (.S 1 5 0x96530) (.B
 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9
 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.H 204937562708)) (.G 5 0x86530))) (.B 5 8 (.B 7 8 (.T
 5 7 8) (.H 1461413937700)) (.H 204869538908))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B
 8 9 (.T 5 8 9) (.G 5 0x98721))) (.H 204737774952)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.G 5 0x96530)))) (.H 204737774934))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.G 5 0x86530))) (.G 5 0x76530))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case112 : Valid 0x8000800c08c00900c40d2006 0x1e00780740321630f287283280f8 := ⟨tree112, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree113 : Tree 13 :=
 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9658724031
 0xcba9658731402) (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba6598742301 0xcba7659842301)
 (.B 3 9 (.P 0xcba6598742301 0xcba7659842301) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 4 10 (.P 0xcb965a8742301 0xcb7a659842301) (.B 3 10 (.P 0xcb965a8742301 0xcb7a659842301) (.B 0 10 (.S 0 5 0xa8721) (.B 1 11 (.S
 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.P 0xca965b8742301 0xc7ba659842301) (.B 3 11 (.P 0xca965b8742301
 0xc7ba659842301) (.B 0 11 (.S 0 5 0xb8721) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.P 0xba965c8742301
 0x7cba659842301) (.B 0 12 (.S 0 5 0xc8721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 5 10 (.S 5 5
 0xa9721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9721))) (.G 5 0xa6530)))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955)))
 (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530)))
 (.B 5 8 (.P 0xcba9658742301 0xcba9658742301) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G
 5 0x98721))) (.B 5 10 (.S 5 5 0xa9721) (.H 204737774955))) (.B 6 9 (.B 7 9 (.P 0xcba9658742301 0xcba9658742301) (.B 8 9 (.T 6 8 9)
 (.G 5 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 5 10 (.S 5 5 0xa9721) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H
 204738194855)) (.G 5 0xa6530))) (.B 7 9 (.T 5 7 9) (.H 1044216259170))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B
 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))))))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5
 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 5 10 (.S 5 5 0xa9821) (.H 204737774955))) (.B 6 9 (.B 7 9 (.T
 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5
 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8 9) (.G 5 0x98632))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1882311435774)) (.G 5 0xa6530)))) (.G 5 0x96530))))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9
 (.T 6 7 9) (.B 5 10 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9721))) (.B 9 10 (.T 5 9 10) (.H 205350414886)))
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1882923655770)) (.G 5 0xa6530)))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9
 10 (.T 5 9 10) (.G 5 0xa9630))) (.H 204737774955))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1882311435738)) (.G 5 0x96530))))) (.B 5 8 (.P
 0xcba9658742301 0xcba9658742301) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.B 6 10 (.B 8 10 (.T 6 8
 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.B 9 10 (.T 5 9 10) (.H 205350414886))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1882923760728))
 (.G 5 0xa6530)))) (.B 7 9 (.B 8 9 (.P 0xcba9658742301 0xcba9658742301) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H
 1461855266190)) (.H 204737774955))) (.H 1882375587038))) (.B 7 9 (.P 0xcba9658742301 0xcba9658742301) (.H 1882311435738)))) (.B 7
 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 7 10 (.B 5 11 (.S 5 5 0xba921) (.B 7 11 (.S 7 5 0xba930) (.H 1880085527352)))
 (.B 9 10 (.T 5 9 10) (.H 624653100697))) (.B 7 10 (.P 0xcba9658742301 0xcba9658742301) (.H 1880051515128))) (.B 5 10 (.B 6 10 (.B
 7 10 (.B 8 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.H 624652890747)) (.B 9 10 (.T 5 9 10)
 (.H 205350414886))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530)))) (.B 5 10 (.B 6 10 (.B 7 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9721))) (.B 7 10 (.B 8 10 (.P 0xcb9a658742301 0xcb9a658742301) (.G 5 0xa8632)) (.H
 1044216259188))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.H 204738194855)) (.G 5 0xa6530)))) (.B 7 9 (.B 8 9 (.P 0xcba9658742301 0xcba9658742301)
 (.G 5 0x98632)) (.H 1044216259170))) (.B 7 9 (.P 0xcba9658742301 0xcba9658742301) (.H 1880017502904)))))))))))))))))))))))))))) (.B
 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8659724031
 0xcba6958731402) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb9865a724031
 0xcb6a958731402) (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 5 6 (.T 1 5 6) (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821)
 (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 204738194837)) (.G 5 0xa6530))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530)))
 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.H 204737774936))) (.B 6 8 (.B 5 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530)))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case113 : Valid 0x4800800c00c04900c40d2086 0xb00740320e30328328128078 := ⟨tree113, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree114 : Tree 13 :=
 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0
 8 (.P 0xcba9657824031 0xcba9568731402) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 3 9 (.S 3 5 0x98741) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10
 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 5 0xa8741) (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 3
 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 9 10 (.T 0 9 10) (.H 624652995739))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721)))
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 6 8 10) (.G 5 0xa8721))) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))) (.B 6 9 (.B 7 9 (.T 6
 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))))) (.G
 5 0x86540))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87640))) (.H 204873516330))) (.B 5 8
 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 10 (.S
 5 5 0xa8721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205009564578)) (.G 5 0xa6530))) (.B 7 8 (.T 3 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H
 1881184009322)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205009564578)) (.G 5 0xa6530))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 7 8 (.T 3 7 8) (.G 5 0x87640))) (.H 204873516330))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))))))))
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204975552354)) (.G 5 0x96530)))
 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1881184008998)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204975552354)) (.G 5 0x96530)))))
 (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87640))) (.H 204873516330))) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))))))))) (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2
 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.S 0 5 0xa9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H
 205009564578)) (.G 5 0xa6530))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 7 9 (.T 6 7 9)
 (.B 8 9 (.T 0 8 9) (.G 5 0x98721))) (.B 8 9 (.T 0 8 9) (.H 1461720263490))))) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8
 9 (.T 0 8 9) (.G 5 0x98632))))) (.B 5 8 (.B 5 10 (.S 5 5 0xa8721) (.H 204873516978)) (.B 6 8 (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10
 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 6 8 10) (.H 625265320694))) (.B 7 10 (.T 5 7 10) (.G 5 0xa7640))) (.H 204873516978))) (.B 6 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.G 5 0x98632)))))) (.B 6 7 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 8 9 (.T 0 8 9) (.B
 6 10 (.B 7 10 (.T 6 7 10) (.H 624652890747)) (.H 204802031298)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.B 6 10 (.B 7 10
 (.T 6 7 10) (.H 624652995705)) (.H 204802031298)))) (.B 8 9 (.T 0 8 9) (.G 5 0x98632)))) (.G 5 0x76540))))))))) (.B 1 10 (.S 1 5
 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 9 (.B 5 10 (.S 5 5 0xa9721)
 (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 205009564578)) (.G 5 0xa6530))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204975552354)) (.G 5 0x96530)))
 (.B 5 9 (.B 5 10 (.S 5 5 0xa9721) (.H 204873516978)) (.H 204873516654))) (.B 6 7 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.B
 6 10 (.B 7 10 (.T 6 7 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9721))) (.H 204802031298)) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540))
 (.G 5 0xa6530)))) (.H 204802031280)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))) (.G 5 0x76540)))))))))))))) (.B
 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721)
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204975552354)) (.G 5 0x96530))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.H 204941540130)) (.G 5 0x86530))) (.B
 5 8 (.B 5 9 (.S 5 5 0x98721) (.H 204873516654)) (.H 204873516330))) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B
 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.H 204802031280)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))))
 (.H 204802031262)) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.G 5 0x86530))) (.G 5 0x76540))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case114 : Valid 0x4000800c00c04900c40d2006 0xb80740320e303283281280f8 := ⟨tree114, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree115 : Tree 13 :=
 (.B 0 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3
 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P
 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 0 10 (.S 0 5 0xa8721) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8
 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7 9) (.H 1043712984404))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721)))
 (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1043678972504)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1043678972504))
 (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T
 5 7 9) (.G 5 0x97632))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 1043468089391)) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.G 5 0x87632)))) (.B
 6 7 (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9)
 (.G 5 0x98721))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9630))) (.H 204737774955)))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1463556713634)) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.H 1461720158496)))) (.B 6 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 0 7 8) (.G 5 0x87632)))))))))))))))) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 5 6 (.T 1 5 6) (.B 5 8 (.B 6 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 204738194837)) (.G 5 0xa6530)))
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5
 8 9) (.G 5 0x98630))) (.H 204737774936))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530))
 (.G 5 0x96530))) (.G 5 0x86530))))))))))))))))) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4
 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204738089843)) (.G 5 0x96530)))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.H 204737984867)) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 5
 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530))
 (.G 5 0x86530))) (.G 5 0x76530)))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case115 : Valid 0x800c00c00900c40d2006 0xf00740320e30728328128078 := ⟨tree115, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree116 : Tree 13 :=
 (.P 0xcba9876534120 0xcba9876534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case116 : Valid 0x1000c00c00901c4052006 0x803202301280280a8038 := ⟨tree116, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree117 : Tree 13 :=
 (.T 3 4 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case117 : Valid 0x6000c04c02900c4052006 0x1803202301281280a8038 := ⟨tree117, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree118 : Tree 13 :=
 (.P 0xcba9867543210 0xcba9867543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case118 : Valid 0x1004400c04c00900c4152046 0x3803202303281280a8038 := ⟨tree118, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree119 : Tree 13 :=
 (.P 0xcba9867534120 0xcba9867534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case119 : Valid 0x2004400c04c00902c4052046 0x1003803202303281281a8038 := ⟨tree119, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree120 : Tree 13 :=
 (.P 0xcba9857613042 0xcba9865713042)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case120 : Valid 0x8004400c0cc00900c4052046 0x3003803202303283281a8038 := ⟨tree120, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree121 : Tree 13 :=
 (.B 0 7 (.P 0xcba9857631402 0xcba9865724031) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768534120 0xcba9687534120)
 (.B 4 8 (.P 0xcba9758613042 0xcba9685713042) (.B 3 8 (.B 0 8 (.P 0xcba9758631402 0xcba9685724031) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.P 0xcba8759613042 0xcba6985713042) (.B 3 9 (.S 3 5 0x98741) (.B 0 9 (.P 0xcba8759631402
 0xcba6985724031) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb9875a613042
 0xcb6a985713042) (.B 3 10 (.S 3 5 0xa8741) (.B 0 10 (.P 0xcb9875a631402 0xcb6a985724031) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 4 11 (.P 0xca9875b613042 0xc6ba985713042) (.B 0 11 (.P 0xca9875b631402 0xc6ba985724031)
 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba9875c613042 0x6cba985713042)
 (.B 0 12 (.P 0xba9875c631402 0x6cba985724031) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 6 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.S 6 5
 0x98540) (.B 7 9 (.B 5 10 (.S 5 5 0xa7621) (.B 6 10 (.S 6 5 0xa8540) (.B 7 10 (.B 9 10 (.T 7 9 10) (.G 5 0xa9530)) (.G 5 0xa7621))))
 (.G 5 0x97621)))) (.B 7 8 (.T 3 7 8) (.G 5 0x87621)))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))
 (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.S 6 5 0x98740) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa8740)
 (.H 1463556608694))))) (.B 7 8 (.T 3 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 624916516526)) (.B 5 10 (.S 5 5
 0xa8721) (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 1463556608694))))))) (.B 6 8 (.P 0xcba9875613042 0xcba9875613042) (.B
 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 624916516526)) (.B 6 9 (.P 0xcba9875613042 0xcba9875613042) (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 6 10 (.P 0xcb9a875613042 0xcb9a875613042) (.H 1463556608694)))))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 7 8 (.T 3 7 8) (.G 5 0x87621))) (.B 6 8 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1881184008998)) (.B 6 9 (.P 0xcba9785613042
 0xcba9785613042) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.P 0xcb9a785613042 0xcb9a785613042) (.H 1463556608694))))))
 (.B 7 8 (.T 3 7 8) (.G 5 0x87621))))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 3 7 8) (.G 5 0x87540))))))))))))))))))))))))
 (.B 0 8 (.P 0xcba9758631402 0xcba9685724031) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120)
 (.B 4 9 (.P 0xcba8759613042 0xcba6985713042) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8759631402 0xcba6985724031)
 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb9875a613042 0xcb6a985713042)
 (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.P 0xcb9875a631402 0xcb6a985724031) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 4 11 (.P 0xca9875b613042 0xc6ba985713042) (.B 0 11 (.P 0xca9875b631402 0xc6ba985724031)
 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba9875c613042 0x6cba985713042)
 (.B 0 12 (.P 0xba9875c631402 0x6cba985724031) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 7 8 (.B 5 9
 (.S 5 5 0x97621) (.B 6 9 (.S 6 5 0x98540) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.B 5 9 (.S 5 5 0x97621) (.H
 204941541102))) (.B 7 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530))
 (.G 5 0x97621)))) (.G 5 0x87621))))) (.B 6 7 (.P 0xcba9875613042 0xcba9875613042) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 5 9 (.S
 5 5 0x98621) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204802346190)) (.G 5 0x97540))) (.G 5 0x87621))) (.B 7 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97540))) (.G 5 0x87540))))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B
 5 9 (.S 5 5 0x98721) (.B 6 9 (.S 6 5 0x98740) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa8740) (.H 1463556608694))))) (.B 7 8
 (.T 5 7 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 624916516526)) (.H 1043058797646)))) (.B 6 8 (.P 0xcba9875613042 0xcba9875613042) (.B 5
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba8975613042 0xcba8975613042) (.H 1462944388644))))) (.B 5 8 (.B 6 8 (.B 7
 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 206639006232)) (.B 5 10 (.S 5 5 0xa8721) (.B 6 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.H 1463556608694)))))) (.B 7 8 (.T 5 7 8) (.G 5 0x87621))) (.B 6 8 (.B 7 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.H 204941541102))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.H
 1462944388644)))))) (.B 6 7 (.P 0xcba9875613042 0xcba9875613042) (.B 5 8 (.B 6 8 (.B 7 8 (.B 5 9 (.B 5 10 (.S 5 5 0xa9821) (.B 7
 10 (.B 8 10 (.T 7 8 10) (.H 204802451166)) (.G 5 0xa7540))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204802346190)) (.G 5 0x97540))) (.B 5
 9 (.B 8 9 (.T 5 8 9) (.H 624652890743)) (.B 6 9 (.P 0xcba9875613042 0xcba9875613042) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 6 10 (.P 0xcb9a875613042 0xcb9a875613042) (.H 1463556608694)))))) (.B 7 8 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 5 8 9) (.G 5 0x98621))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 204802346190)) (.G 5 0x97540))) (.G 5 0x87621))) (.B 6 8 (.P 0xcba9875613042
 0xcba9875613042) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba8975613042 0xcba8975613042) (.H 1462944388644))))))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case121 : Valid 0x4004400c04c04900c4052046 0xb00380320a303283281a8038 := ⟨tree121, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree122 : Tree 13 :=
 (.B 0 7 (.P 0xcba9857631402 0xcba9865724031) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768534120 0xcba9687534120)
 (.B 4 8 (.P 0xcba9758613042 0xcba9685713042) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.P 0xcba9758631402 0xcba9685724031)
 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.P 0xcba8759613042 0xcba6985713042)
 (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.P 0xcba8759631402 0xcba6985724031) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb9875a613042 0xcb6a985713042) (.B 3 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 0 10 (.P 0xcb9875a631402 0xcb6a985724031) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120)
 (.B 4 11 (.P 0xca9875b613042 0xc6ba985713042) (.B 0 11 (.P 0xca9875b631402 0xc6ba985724031) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210)
 (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba9875c613042 0x6cba985713042) (.B 0 12 (.P 0xba9875c631402 0x6cba985724031)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 7 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.S 6 5 0x98540) (.B
 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.B 5 9 (.S 5 5 0x97621) (.H 204737984870))) (.B 7 8 (.B 5 9 (.S 5 5 0x97621)
 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.G 5 0x87621))))) (.B
 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.B 5 9 (.P 0xcba8796543210 0xcba7986543210) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530))
 (.G 5 0x97530))) (.G 5 0x87530)))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.S 6 5 0x98740) (.B 5 10 (.S
 5 5 0xa8721) (.B 6 10 (.S 6 5 0xa8740) (.H 1463556608694))))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7
 9) (.H 205962529873)) (.H 1042727356670))))) (.B 6 8 (.P 0xcba9875613042 0xcba9875613042) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.P 0xcba8975613042 0xcba8975613042) (.H 1462944388644))))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8
 (.T 5 7 8) (.G 5 0x87621))) (.B 6 8 (.B 7 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba7985613042 0xcba8795613042)
 (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.H 204737984870))) (.B
 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.H 1462944388644)))))) (.B 6 7 (.P 0xcba9875613042
 0xcba9875613042) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 6 8 (.P 0xcba9785613042 0xcba9785613042) (.H 1462332168594))))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case122 : Valid 0x4400c04c00900c4052046 0xf00380320a307283281a8038 := ⟨tree122, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree123 : Tree 13 :=
 (.P 0xcba9867543210 0xcba9867543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case123 : Valid 0x1004000c04c00900c4152006 0x3c03202303281280a8078 := ⟨tree123, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree124 : Tree 13 :=
 (.P 0xcba9867534120 0xcba9867534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case124 : Valid 0x2004000c04c00902c4052006 0x1003c03202303281281a8078 := ⟨tree124, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree125 : Tree 13 :=
 (.T 3 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case125 : Valid 0xc004000c0cc04900c4052006 0x3003c03202303283281a8078 := ⟨tree125, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree126 : Tree 13 :=
 (.P 0xcba9856713042 0xcba9856713042)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case126 : Valid 0x8804000c0cc00900c4052086 0x7003c03202307283281a8078 := ⟨tree126, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree127 : Tree 13 :=
 (.P 0xcba9768543210 0xcba9687543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case127 : Valid 0x2008004000c0cc00900c4252006 0x7803c03202307283281a80f8 := ⟨tree127, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree128 : Tree 13 :=
 (.P 0xcba9768534120 0xcba9687534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case128 : Valid 0x4008004000c0cc00904c4052006 0x2007803c03202307283283a80f8 := ⟨tree128, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree129 : Tree 13 :=
 (.S 4 5 0x87632)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case129 : Valid 0x10008004000c1cc00900c4052006 0x6007803c03202307287283a80f8 := ⟨tree129, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree130 : Tree 13 :=
 (.B 0 8 (.P 0xcba9768534120 0xcba9687534120) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120)
 (.B 4 9 (.S 4 5 0x97632) (.B 3 9 (.B 0 9 (.P 0xcba7658924031 0xcba5698731402) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2
 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 3 10 (.S 3 5 0xa9841) (.B 5 6 (.B 6 7 (.T 4 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B
 6 9 (.B 8 9 (.T 3 8 9) (.B 6 10 (.B 7 10 (.B 8 10 (.T 7 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821))) (.H 1042727251747)) (.B 7 10
 (.B 8 10 (.T 7 8 10) (.G 5 0xa8621)) (.G 5 0xa7621)))) (.B 8 9 (.T 3 8 9) (.G 5 0x98621))) (.G 5 0x87621))) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 3 8 9) (.G 5 0x98540))))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210) (.B 6 7 (.T 4 6 7) (.G 5 0x76530))))))))
 (.B 0 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.S 4 5 0xa7632) (.B
 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 6 7 (.T 4 6 7) (.B 6 8 (.B 7 8 (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 6 10 (.B 8 10
 (.T 6 8 10) (.B 9 10 (.T 0 9 10) (.G 5 0xa9821))) (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 625596761006)) (.G 5 0xa7621)))) (.B 7 9 (.B
 8 9 (.T 7 8 9) (.H 1043092809240)) (.G 5 0x97621))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 6 10 (.B 8 10 (.T 6 8 10) (.B 9 10 (.T 0 9 10)
 (.G 5 0xa9821))) (.H 1043024785764))) (.H 1043024785440))) (.B 7 8 (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 7 10 (.B 8 10 (.T 7 8 10) (.B 9
 10 (.T 0 9 10) (.G 5 0xa9821))) (.H 1042727251747))) (.H 1042727251729)) (.G 5 0x87621)))) (.B 5 6 (.B 5 7 (.B 6 7 (.T 4 6 7) (.B
 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 10 (.S 5 5 0xa7621) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.H 1461881322544))) (.B 7 8
 (.P 0xcba9867543210 0xcba9867543210) (.G 5 0x87621))))) (.B 6 7 (.T 4 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 6 9 (.B 7 9 (.B
 8 9 (.T 7 8 9) (.B 5 10 (.S 5 5 0xa8621) (.B 6 10 (.B 7 10 (.B 8 10 (.T 7 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821))) (.G 5 0xa7530))
 (.H 205005587462)))) (.H 1042727251729)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98621)) (.G 5 0x97621))) (.G 5 0x87621))) (.B 6 8 (.B
 5 10 (.B 6 10 (.T 5 6 10) (.H 1461779286844)) (.B 6 10 (.B 8 10 (.T 6 8 10) (.G 5 0xa8540)) (.H 205005587462))) (.B 7 8 (.B 5 10
 (.B 6 10 (.T 5 6 10) (.H 1461779286844)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.G 5 0xa8540)) (.G 5 0xa7530))) (.G 5 0x87621)))))) (.B 5
 7 (.P 0xcba9867543210 0xcba9867543210) (.B 6 7 (.T 4 6 7) (.G 5 0x76530))))))))) (.B 4 10 (.S 4 5 0xa7632) (.B 0 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 5 6 (.B 5 7 (.B 6 7 (.T 4 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T
 6 8 9) (.G 5 0x98540)) (.H 1461847310320))) (.B 7 8 (.P 0xcba9867543210 0xcba9867543210) (.G 5 0x87621))))) (.B 6 7 (.T 4 6 7) (.B
 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 5 9 (.S 5 5 0x98621) (.B 7 9 (.B 8 9 (.T 7 8 9) (.B 5 10 (.S 5 5 0xa8621) (.H 204975553668)))
 (.G 5 0x97530))) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.B 6 9 (.T 5 6 9) (.H 1461779286520)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98540))
 (.H 204971575238))) (.B 7 8 (.B 5 9 (.B 6 9 (.T 5 6 9) (.H 1461779286520)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98540)) (.G 5 0x97530)))
 (.G 5 0x87621)))))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210) (.B 6 7 (.T 4 6 7) (.G 5 0x76530))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case130 : Valid 0x8008004000c0cc08900c4052006 0x16007803c03212307287283a80f8 := ⟨tree130, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree131 : Tree 13 :=
 (.B 0 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.S 4 5 0x97632) (.B 3
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.S 4 5 0xa7632) (.B 3 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.B 5 6 (.B 5 7 (.B 6 7 (.T 4 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B
 5 9 (.S 5 5 0x97621) (.B 8 9 (.T 0 8 9) (.B 5 10 (.S 5 5 0xa7621) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1464169038660)) (.H 1461881322544)))))
 (.B 7 8 (.P 0xcba9867543210 0xcba9867543210) (.G 5 0x87621))))) (.B 6 7 (.T 4 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 8 9 (.T 0 8 9)
 (.H 1042727356704))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10 (.T 5 6 10) (.H 1461779286844))
 (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1464169038660)) (.H 205005587462))))) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T
 0 8 9) (.G 5 0x98621))))))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210) (.B 6 7 (.T 4 6 7) (.G 5 0x76530)))))))) (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.S 4 5 0xa7632) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 6 (.B 5 7 (.B 6 7 (.T 4 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5
 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.S 5 5 0xa7621) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1463556818646)) (.H 205005588110))))
 (.H 1461847310320))) (.B 7 8 (.P 0xcba9867543210 0xcba9867543210) (.G 5 0x87621))))) (.B 6 7 (.T 4 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8)
 (.B 7 8 (.B 5 9 (.S 5 5 0x98621) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1042727356704)) (.G 5 0x97530))) (.G 5 0x87621))) (.B 6 8 (.B 5 9
 (.B 6 9 (.T 5 6 9) (.H 1461779286520)) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 8 10
 (.T 6 8 10) (.H 1463556818646)) (.H 205005587462)))) (.H 204971575238))) (.B 7 8 (.B 5 9 (.B 6 9 (.T 5 6 9) (.H 1461779286520)) (.B
 7 9 (.B 8 9 (.T 7 8 9) (.H 1042727356704)) (.G 5 0x97530))) (.G 5 0x87621)))))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210) (.B
 6 7 (.T 4 6 7) (.G 5 0x76530)))))))))))))) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120)
 (.B 4 9 (.S 4 5 0x97632) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 5 6 (.B 5
 7 (.B 6 7 (.T 4 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204971575562)))
 (.H 1461813298096)))) (.B 6 7 (.T 4 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.H 1461779286196)) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204971575238))) (.H 204937563014))))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 6 7 (.T 4 6 7) (.G 5 0x76530))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case131 : Valid 0x8004000c0cc00900c4052006 0x1e007803c0321230f287283a80f8 := ⟨tree131, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree132 : Tree 13 :=
 (.P 0xcba9867534120 0xcba9867534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case132 : Valid 0x4804000c04c04900c4052086 0xb003c0320a303283281a8078 := ⟨tree132, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree133 : Tree 13 :=
 (.P 0xcba9768543210 0xcba9687543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case133 : Valid 0x2004004000c04c04900c4252006 0xb803c0320a303283281a80f8 := ⟨tree133, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree134 : Tree 13 :=
 (.P 0xcba9768534120 0xcba9687534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case134 : Valid 0x4004004000c04c04904c4052006 0x200b803c0320a303283283a80f8 := ⟨tree134, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree135 : Tree 13 :=
 (.P 0xcba9786543210 0xcba9786543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case135 : Valid 0x10004004000c14c04900c4052006 0x600b803c0320a303287283a80f8 := ⟨tree135, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree136 : Tree 13 :=
 (.P 0xcba9687534120 0xcba9768534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case136 : Valid 0x8004004000c04c0c900c4052006 0x1600b803c0321a303287283a80f8 := ⟨tree136, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree137 : Tree 13 :=
 (.P 0xcba8769543210 0xcba6987543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case137 : Valid 0x4001004004000c04c04900c4452106 0x1e00b803c0321a30b287283a80f8 := ⟨tree137, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree138 : Tree 13 :=
 (.P 0xcba8769534120 0xcba6987534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case138 : Valid 0x8001004004000c04c04908c4052106 0x401e00b803c0321a30b287287a80f8 := ⟨tree138, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree139 : Tree 13 :=
 (.P 0xcba8796543210 0xcba7986543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case139 : Valid 0x20001004004000c24c04900c4052106 0xc01e00b803c0321a30b28f287a80f8 := ⟨tree139, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree140 : Tree 13 :=
 (.P 0xcba8697534120 0xcba7968534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case140 : Valid 0x10001004004000c04c14900c4052106 0x2c01e00b803c0323a30b28f287a80f8 := ⟨tree140, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree141 : Tree 13 :=
 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb986a7534120 0xcb7a968534120) (.B 0 10 (.S 0 5 0xa9821) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P
 0xca9876b534120 0xc6ba987534120) (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca986b7534120 0xc7ba968534120) (.B
 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 3 12 (.P 0xba986c7534120 0x7cba968534120) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 7 8 (.B 5 9
 (.S 5 5 0x97621) (.B 6 9 (.B 7 9 (.B 8 9 (.T 0 8 9) (.B 5 10 (.S 5 5 0xa7621) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1464169038660)) (.B
 7 10 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0xa7621))))) (.B 8 9 (.T 0 8 9) (.H 624652995701))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120)
 (.G 5 0x97621)))) (.B 8 9 (.T 0 8 9) (.H 624652890743))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))))) (.B 6 7
 (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.H 625265215715))) (.B 8 9 (.T 0 8 9) (.G 5 0x98621))))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.G 5 0x98721))) (.B 8 9 (.T 0 8 9) (.H 625562748134))))
 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.G 5 0x98621))))) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 8 9 (.T 0 8 9)
 (.H 1042727356704))) (.B 6 8 (.B 7 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 0 8 9) (.B 5 10 (.B 6 10 (.T 5 6 10)
 (.B 7 10 (.B 8 10 (.T 7 8 10) (.H 625596761006)) (.G 5 0xa7621))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1464169038660)) (.B 7 10 (.B
 8 10 (.T 7 8 10) (.H 625596761006)) (.G 5 0xa7540)))))) (.B 8 9 (.T 0 8 9) (.H 624652890743))) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 0 8 9) (.G 5 0x98621))))))) (.B 5 7 (.P 0xcba9867534120 0xcba9867534120) (.B 6 7 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 6 9 (.B
 7 9 (.T 6 7 9) (.B 8 9 (.T 0 8 9) (.G 5 0x98721))) (.B 8 9 (.T 0 8 9) (.H 625562748134)))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120)
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 624916516526)) (.H 1043058797646)))) (.B 6 8 (.B 7 8 (.B 6 9 (.B 7 9 (.B 8 9 (.T 0 8 9) (.B 6 10 (.B
 8 10 (.T 6 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821))) (.B 7 10 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0xa7621)))) (.B 8 9 (.T
 0 8 9) (.H 624652995701))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x97621))) (.B 8 9 (.T 0 8 9) (.H 624652890743))) (.B
 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621)))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case141 : Valid 0x2001004004000c04c04900c4052306 0x3c01e00b803c0323a31b28f287a80f8 := ⟨tree141, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree142 : Tree 13 :=
 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb986a7534120 0xcb7a968534120) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca986b7534120 0xc7ba968534120)
 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 3 12 (.P 0xba986c7534120 0x7cba968534120) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 7 8 (.B 5 9
 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.S 5 5 0xa7621) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1463556818646)) (.H 205005588110))))
 (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x97621)))) (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 624652890743))
 (.B 5 10 (.S 5 5 0xa7621) (.H 204971576210))))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))))) (.B 6 7 (.B 5 9 (.B
 6 9 (.T 5 6 9) (.B 5 10 (.S 5 5 0xa9621) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.H 1461881323192)))) (.B 6 9 (.B 7 9 (.T
 6 7 9) (.G 5 0x97540)) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 204971576210)))) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B
 5 9 (.S 5 5 0x98621) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1042727356704)) (.G 5 0x97540))) (.G 5 0x87621))) (.B 6 8 (.B 7 8 (.B 5 9 (.B
 6 9 (.T 5 6 9) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1042727461662)) (.G 5 0x97621))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1463556818646)) (.H 205005588110)))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1042727461662))
 (.G 5 0x97540)))) (.B 5 9 (.B 6 9 (.T 5 6 9) (.B 5 10 (.S 5 5 0xa9621) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 624652890761)) (.H 1461881323192))))
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 624652890743)) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 204971576210))))) (.B 7 8 (.B 5 9
 (.B 6 9 (.T 5 6 9) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98621)) (.G 5 0x97621))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 1042727356704)) (.G
 5 0x97540))) (.G 5 0x87621)))))) (.B 5 7 (.P 0xcba9867534120 0xcba9867534120) (.B 6 7 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9
 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10)
 (.G 5 0xa9621))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.G 5 0xa7540)) (.G 5 0xa6530)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5
 0x96530)))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 624916516526)) (.H 1043058797646)))) (.B
 5 8 (.B 6 8 (.B 7 8 (.B 5 9 (.B 6 9 (.B 8 9 (.T 5 8 9) (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.B 9 10 (.T 6 9 10)
 (.G 5 0xa9821))) (.G 5 0xa6530)))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x97621))) (.B 6 9 (.B 5 10 (.P 0xcb9a867534120
 0xcb9a867534120) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9530)) (.G 5 0xa6530))) (.G 5 0x96530))) (.B 5 9 (.B 8 9 (.T 5 8 9) (.H 624652890743))
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 624652890743)) (.G 5 0x96530)))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))) (.B
 6 8 (.B 7 8 (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.T 6 8 9) (.B 5 10 (.B 6 10 (.B 8 10 (.T 6 8 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821)))
 (.B 7 10 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0xa7621))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.B 9 10 (.T 6 9 10) (.G 5 0xa9821)))
 (.G 5 0xa6530)))) (.B 8 9 (.T 6 8 9) (.H 624652995701))) (.B 7 9 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x97621))) (.B 6 9 (.B
 8 9 (.T 6 8 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 1463556818646)) (.G 5 0xa6530))))
 (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 624652890743)) (.B 5 10 (.B 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B
 9 10 (.T 5 9 10) (.G 5 0xa9621))) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 624652890761)) (.G 5 0xa6530)))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H
 624652890743)) (.G 5 0x96530)))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case142 : Valid 0x1004004000c04c04900c4052106 0x3e01e00b803c0323a31b28f287a82f8 := ⟨tree142, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree143 : Tree 13 :=
 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 3 9 (.P 0xcba8697534120 0xcba7968534120) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb986a7534120 0xcb7a968534120)
 (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120)
 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca986b7534120 0xc7ba968534120) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210)
 (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.P 0xba986c7534120 0x7cba968534120)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530))
 (.H 204971575562))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))))) (.B 6 7 (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 5 9 (.S
 5 5 0x98621) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.H 1461847310644)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.B 5 9
 (.P 0xcba8976543210 0xcba8976543210) (.H 204937563662)))) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 5 9 (.S 5 5 0x98621) (.B 7 9 (.B
 8 9 (.T 7 8 9) (.H 204802346190)) (.G 5 0x97540))) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9
 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204971575562))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.H 204937563662)))))) (.B 5
 7 (.P 0xcba9867534120 0xcba9867534120) (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T
 5 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8 9) (.H 625562748134))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97540)) (.G 5 0x96530)))) (.B 7
 8 (.P 0xcba9867534120 0xcba9867534120) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.H 1043058797646)) (.B 6 9 (.B 7 9 (.T
 6 7 9) (.G 5 0x97540)) (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87540)) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 5 9 (.B
 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 204738194837)) (.G 5 0xa6530))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861))
 (.G 5 0x96530))) (.B 7 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8967534120 0xcba8967534120)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case143 : Valid 0x4004000c04c04900c4052006 0x1f00b803c0321a30b287283a81f8 := ⟨tree143, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree144 : Tree 13 :=
 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768534120 0xcba9687534120) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120)
 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.S 0 5 0x98721) (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 0 10 (.S 0 5 0xa8721) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 6 9 (.B 8 9 (.T 6 8
 9) (.H 624652890743)) (.H 1042727251712))) (.B 7 8 (.T 0 7 8) (.G 5 0x87621)))) (.B 6 7 (.B 5 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.T 5 6 9) (.B 5 10 (.S 5 5 0xa9621) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1464168933666)) (.H 1461881323192))))
 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1463556713634)) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 204971576210)))))) (.B 6 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 0 7 8) (.G 5 0x87621))))) (.B 5 7 (.B 6 7 (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7
 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 7 9 (.T 5 7 9) (.H 624950528426))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5
 0x98721))) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 624916516526)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 624916516526))
 (.G 5 0x96530))))) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.H 1042727251712))
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 624652890743)) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.G 5 0x87621)))) (.B 6 7 (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.B 7 8 (.T 0 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.B 5 10 (.B 6
 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 5 9 10) (.G 5 0xa9621))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1464168933666)) (.G
 5 0xa6530)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1463556713634)) (.G 5 0x96530)))) (.B 7 8 (.T 0 7 8) (.H 1461720158496)))) (.B 6 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 0 7 8) (.G 5 0x87621)))))))))))))))) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B
 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120)
 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 0 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 5 6 (.B 5 7 (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204971575562)))
 (.B 5 9 (.S 5 5 0x97621) (.H 204937563662)))) (.B 6 7 (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 5 9 (.S 5 5 0x98621) (.B 6 9 (.B 7 9 (.T 6 7
 9) (.B 5 10 (.S 5 5 0xa8621) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1463556713670)) (.H 205005588110)))) (.H 1461847310644)))) (.B 6 8
 (.B 7 8 (.T 6 7 8) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1462944493620)) (.H 204971575562))))
 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.H 204937563662)))) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 5 9 (.S 5 5 0x98621) (.B
 7 9 (.B 8 9 (.T 7 8 9) (.H 206574749903)) (.H 1042727251729))) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204971575562))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.H 204937563662))))))
 (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721)))
 (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 624916516526)) (.G 5 0x96530))))) (.B
 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))) (.B
 5 8 (.B 6 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530))) (.B 7 8 (.T 5 7 8) (.G 5 0x87621)))
 (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530))))
 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 8 9 (.T 5 8
 9) (.H 625562748134))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721))) (.G 5 0x96530)))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98621))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B
 6 10 (.B 7 10 (.T 6 7 10) (.H 1463556713670)) (.G 5 0xa6530)))) (.G 5 0x96530)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1462944493620)) (.G 5 0x96530)))) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 5 9 (.B 5
 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 204738194837)) (.G 5 0xa6530))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861))
 (.G 5 0x96530))) (.B 7 8 (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98621))) (.B 7 9 (.B 8 9
 (.T 7 8 9) (.H 204738089861)) (.H 1042727251729))) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9
 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530)))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case144 : Valid 0x804000c04c00900c4052086 0xf003c0320a307283281a8078 := ⟨tree144, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree145 : Tree 13 :=
 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768534120 0xcba9687534120) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 0 9 (.P 0xcba8796543210 0xcba7986543210) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5
 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204971575562))) (.H 1461813298096)))) (.B 6 7 (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.H 204937563014))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.H
 204903551114)))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204738089843)) (.G 5 0x96530)))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.H 204737984867)) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 5
 7 8) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530)))
 (.G 5 0x86530)))) (.B 6 7 (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.G 5 0x86530)))
 (.G 5 0x76530))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case145 : Valid 0x4000c04c00900c4052006 0xf803c0320a307283281a80f8 := ⟨tree145, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree146 : Tree 13 :=
 (.P 0xcba9876534120 0xcba9876534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case146 : Valid 0x2000c00c02900c4052006 0x5803206301281280a8038 := ⟨tree146, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree147 : Tree 13 :=
 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867534120 0xcba9867534120) (.B 4 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 3 7 (.P 0xcba9867534120 0xcba9867534120) (.B 0 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768534120 0xcba9687534120)
 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.P 0xcba9768534120 0xcba9687534120) (.B 0 8 (.S 0 5 0x87621) (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120) (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.P 0xcba8769534120
 0xcba6987534120) (.B 0 9 (.S 0 5 0x97621) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120)
 (.B 4 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 3 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 0 10 (.S 0 5 0xa7621) (.B 1 11 (.P
 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 4 11 (.P 0xca9876b543210 0xc6ba987543210) (.B
 3 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9876c534120 0x6cba987534120)
 (.B 4 12 (.P 0xba9876c543210 0x6cba987543210) (.B 3 12 (.P 0xba9876c534120 0x6cba987534120) (.B 5 6 (.B 5 7 (.B 6 7 (.T 0 6 7) (.B
 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 7 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.B 7 9 (.P 0xcba9867534120
 0xcba9867534120) (.G 5 0x97621)))) (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 624040565720)))) (.B 7
 8 (.P 0xcba9867534120 0xcba9867534120) (.G 5 0x87621))))) (.B 6 7 (.T 0 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 7 9 (.B 8 9 (.T
 7 8 9) (.H 624040670712)) (.H 624040565737)) (.G 5 0x87621))) (.B 6 8 (.B 7 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6
 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 7 9 (.P 0xcba8976534120 0xcba8976534120) (.H 1462944493620)) (.H 624040565720)))) (.B 7 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.P 0xcba8976534120 0xcba8976534120) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.G 5
 0x87621)))))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210) (.B 6 7 (.T 0 6 7) (.B 5 8 (.B 6 8 (.B 7 8 (.B 5 9 (.B 8 9 (.T 5 8 9)
 (.B 5 10 (.S 5 5 0xa9821) (.B 6 10 (.B 8 10 (.T 6 8 10) (.H 206574854882)) (.H 1464168828672)))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.B 5
 10 (.P 0xcb9a867543210 0xcb9a867543210) (.H 204738089865))) (.H 1463556608640))) (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 624652890743)) (.H
 624040565720))) (.B 7 8 (.P 0xcba9867543210 0xcba9867543210) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 1463556608640))) (.H 1462944388608))))))))))))))))))))))))))))) (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768534120 0xcba9687534120) (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.P 0xcba9768534120
 0xcba9687534120) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120
 0xcba6987534120) (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.P 0xcba8769534120 0xcba6987534120) (.B 0 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 3 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 0 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 4 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 3 11 (.P 0xca9876b534120
 0xc6ba987534120) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba9876c543210
 0x6cba987543210) (.B 3 12 (.P 0xba9876c534120 0x6cba987534120) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6
 8 (.B 7 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621))))
 (.B 5 9 (.S 5 5 0x97621) (.H 204737984870))) (.B 7 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.P 0xcba8976534120 0xcba8976534120) (.B 7
 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.G 5 0x87621))))) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.B
 5 9 (.P 0xcba8796543210 0xcba7986543210) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97530))) (.G 5 0x87530)))) (.B 5 7 (.B
 6 7 (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.S 5 5 0x98721) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 205962529873)) (.B 5 10 (.S 5 5 0xa8721) (.B
 6 10 (.P 0xcb9a876543210 0xcb9a876543210) (.H 1463556608694)))))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210)
 (.H 204737984870))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.H 1462944388644)))))
 (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 5 7 8) (.G 5 0x87621))) (.B 6 8 (.B 7 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.B 7 9 (.B 8 9 (.T 7 8 9) (.G 5 0x98530)) (.G 5 0x97621)))) (.B 5 9
 (.P 0xcba8976543210 0xcba8976543210) (.H 204737984870))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba8976543210
 0xcba8976543210) (.H 1462944388644)))))) (.B 6 7 (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530))
 (.B 5 9 (.P 0xcba8796543210 0xcba7986543210) (.B 6 9 (.P 0xcba8976534120 0xcba8976534120) (.H 1462944388644))))) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.H 1462332168594))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case147 : Valid 0x400c00c00900c4052046 0x7803206303281280a8038 := ⟨tree147, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree148 : Tree 13 :=
 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867534120 0xcba9867534120) (.B 4 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 3 7 (.P 0xcba9867534120 0xcba9867534120) (.B 0 7 (.P 0xcba9867543210 0xcba9867543210) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 2 8 (.P 0xcba9768534120 0xcba9687534120) (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.P 0xcba9768534120 0xcba9687534120)
 (.B 0 8 (.P 0xcba9768543210 0xcba9687543210) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769534120 0xcba6987534120)
 (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.P 0xcba8769534120 0xcba6987534120) (.B 0 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 4 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 3 10 (.P 0xcb9876a534120 0xcb6a987534120) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b534120 0xc6ba987534120)
 (.B 4 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 3 11 (.P 0xca9876b534120 0xc6ba987534120) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210)
 (.B 2 12 (.P 0xba9876c534120 0x6cba987534120) (.B 4 12 (.P 0xba9876c543210 0x6cba987543210) (.B 3 12 (.P 0xba9876c534120 0x6cba987534120)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.S 5 5 0x87621) (.B 6 8 (.B 5 9 (.S 5 5 0x97621) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530))
 (.H 204738089827))) (.H 205350204864)))) (.B 6 7 (.B 5 8 (.P 0xcba9786534120 0xcba9786534120) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530))
 (.H 204737984850))) (.B 5 8 (.P 0xcba9786534120 0xcba9786534120) (.H 204737879875)))) (.B 5 7 (.P 0xcba9867534120 0xcba9867534120)
 (.B 6 7 (.B 5 8 (.P 0xcba9768534120 0xcba9687534120) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.G 5 0x86530))) (.G 5 0x76530)))))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case148 : Valid 0xc00c00900c4052006 0x7c03206303281280a8078 := ⟨tree148, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree149 : Tree 13 :=
 (.P 0xcba9876520413 0xcba9876520413)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case149 : Valid 0x2402c0090044052006 0x800300280a8028018 := ⟨tree149, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree150 : Tree 13 :=
 (.T 1 3 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case150 : Valid 0x1400c0190044052006 0x2802300280a8028018 := ⟨tree150, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree151 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case151 : Valid 0x600c0090044052026 0x3802301280a8028018 := ⟨tree151, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree152 : Tree 13 :=
 (.P 0xcba9875643210 0xcba9875643210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case152 : Valid 0x1800400c00901440d2006 0x3a02301280a8028038 := ⟨tree152, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree153 : Tree 13 :=
 (.P 0xcba9875620413 0xcba9875620413)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case153 : Valid 0x4800404c00900440d2006 0x1003a02301281a8028038 := ⟨tree153, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree154 : Tree 13 :=
 (.T 1 3 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case154 : Valid 0x2800400c02900440d2006 0x5003a06301281a8028038 := ⟨tree154, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree155 : Tree 13 :=
 (.T 0 1 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case155 : Valid 0xc00400c00900440d2046 0x7003a06303281a8028038 := ⟨tree155, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree156 : Tree 13 :=
 (.S 1 5 0x76530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case156 : Valid 0x1000800400c00900441d2006 0x7403a06303281a8028078 := ⟨tree156, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree157 : Tree 13 :=
 (.T 2 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case157 : Valid 0xa000800408c00902440d2006 0x1007403a06303281a8128078 := ⟨tree157, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree158 : Tree 13 :=
 (.P 0xcba9865710324 0xcba9857602143)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case158 : Valid 0x6000800400c04902440d2006 0x9007403a0e303281a8128078 := ⟨tree158, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree159 : Tree 13 :=
 (.T 0 2 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case159 : Valid 0x2800800400c00902440d2086 0xd007403a0e307281a8128078 := ⟨tree159, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree160 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case160 : Valid 0x2002000800400c00902442d2006 0xd807403a0e307281a81280f8 := ⟨tree160, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree161 : Tree 13 :=
 (.B 4 8 (.T 2 4 8) (.B 3 8 (.P 0xcba9765810324 0xcba9587602143) (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x98740)
 (.B 4 9 (.B 3 9 (.T 3 4 9) (.B 0 9 (.P 0xcba8765931402 0xcba5987624031) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7
 8 (.T 2 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98730))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))))
 (.B 7 8 (.T 2 7 8) (.H 205350204898))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9785643210
 0xcba9785643210) (.B 7 8 (.T 2 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))
 (.B 3 9 (.P 0xcba9658734120 0xcba9658734120) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa8740) (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 3 10 (.P 0xcb9a658734120 0xcb9a658734120) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb8740) (.B 4 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 3 11 (.P 0xca9b658734120 0xc9ba658734120) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc8740) (.B 4 12 (.P 0xba9c876543210 0x9cba876543210)
 (.B 3 12 (.P 0xba9c658734120 0x9cba658734120) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 2 7 8) (.B 5 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98741))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96532)))) (.B 7 8 (.T 2 7 8)
 (.H 205350204898))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.P 0xcba9657834120 0xcba9568734120) (.H
 204737774917))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case161 : Valid 0x4002000800400c00906440d2006 0x200d807403a0e307281a83280f8 := ⟨tree161, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree162 : Tree 13 :=
 (.B 3 8 (.T 3 4 8) (.B 0 8 (.P 0xcba9765831402 0xcba9587624031) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 4 9 (.P 0xcba7986520413 0xcba8796520413) (.B 3 9 (.B 0 9 (.P 0xcba8765942301 0xcba5987642301) (.B 1 10 (.S 1 5 0xa6530) (.B 2
 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.P 0xcb97a86520413 0xcb8a796520413) (.B 3 10 (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.B 5
 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 5 8 10) (.H 626107885982))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6540)))))
 (.B 7 9 (.T 5 7 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1881218021564)) (.H 204873517014)))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x96540)))) (.B 7 8 (.T 5 7 8) (.H 1461813297484))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B
 7 8 (.T 5 7 8) (.H 205515770210)) (.H 204737774917))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))) (.B 0 10 (.B
 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.P 0xca97b86520413 0xc8ba796520413) (.B 3 11 (.P 0xcab9876543210 0xcab9876543210)
 (.B 0 11 (.P 0xc76598ba31402 0xc6587ba924031) (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 4 12 (.P 0xba97c86520413 0x8cba796520413)
 (.B 3 12 (.P 0xbac9876543210 0xacb9876543210) (.B 0 12 (.P 0xb76598ca31402 0x6c587ba924031) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B
 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 5 8 10) (.H
 626107885982))) (.B 6 10 (.B 7 10 (.T 6 7 10) (.B 8 10 (.T 6 8 10) (.H 626107885982))) (.G 5 0xa6532))))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x96540)))) (.B 7 8 (.T 5 7 8) (.H 1461813297484))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530)))
 (.B 5 8 (.B 6 8 (.P 0xcb9a786520413 0xcb9a786520413) (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x76530)))))))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 6 9
 (.B 5 10 (.B 7 10 (.T 5 7 10) (.B 8 10 (.T 5 8 10) (.G 5 0xa8730))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530)))
 (.B 7 9 (.T 5 7 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1881218021564)) (.H 204873517014)))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x96540)))) (.B 7 8 (.T 5 7 8) (.H 1461813297484))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B
 7 8 (.T 5 7 8) (.H 205515770210)) (.H 204737774917))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))) (.B 0
 9 (.P 0xcba9786520413 0xcba9786520413) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.P 0xcb97a86520413 0xcb8a796520413)
 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a786520413 0xcb9a786520413) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 4 11 (.P 0xca97b86520413 0xc8ba796520413) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.P 0xca9b786520413 0xc9ba786520413)
 (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 4 12 (.P 0xba97c86520413 0x8cba796520413) (.B 3 12 (.P 0xba9c876543210 0x9cba876543210)
 (.B 0 12 (.P 0xba9c786520413 0x9cba786520413) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98730))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8)
 (.H 1461813297484))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786520413 0xcba9786520413)
 (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case162 : Valid 0x10002000800410c00902440d2006 0x600d807403a0e307285a83280f8 := ⟨tree162, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree163 : Tree 13 :=
 (.B 3 8 (.B 0 8 (.P 0xcba9765842301 0xcba9587642301) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 0 9 (.P 0xcba8765942301 0xcba5987642301) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B
 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98740))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x96540)))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1881184009016)) (.H 204873516672)))) (.B 6 8 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x86540))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.H 205519747632)) (.H 204802031245))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x76530))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb6579a824031 0xcb6758a931402) (.B 0 10 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B
 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98741))) (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 0 9 10) (.G 5 0xa9532)))))
 (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86540))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.H 205519747632)) (.H 204802031245))) (.B
 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8)
 (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98741))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96532)))) (.B
 7 8 (.T 5 7 8) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1881184009340)) (.H 204873516996)))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x86540))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.H 205519747632)) (.H 204802031245))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G
 5 0x76530))))))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5
 8 9) (.G 5 0x98740))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9)
 (.H 1881184009016)) (.H 204873516672)))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86540))) (.B 5 8 (.B 7 8 (.T 5 7 8)
 (.H 205519747632)) (.H 204802031245))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530)))))))))) (.B 0 8 (.B 1 9 (.S 1
 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb657a9842301 0xcb7658a942301) (.B 0 10 (.S
 0 5 0xa9821) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 0 8 9)
 (.G 5 0x98741))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96532)))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 8 9 (.T 0 8 9) (.G 5 0x98632))) (.H 1461141009162))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86532))) (.B 5 10 (.B
 7 10 (.T 5 7 10) (.H 205350099976)) (.H 204737774919))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))) (.B 5 6
 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98741))) (.B
 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5
 0x98741))) (.H 1461141009162)))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86532))) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 205350099958))
 (.H 204737774918))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))))) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98730))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8)
 (.H 205350204898))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.H 205350099940)) (.H
 204737774917))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76530))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case163 : Valid 0x2000800400c00902440d2006 0x1600d807403a1e307285a83280f8 := ⟨tree163, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree164 : Tree 13 :=
 (.B 4 7 (.P 0xcba9876520413 0xcba9876520413) (.B 3 7 (.B 0 7 (.P 0xcba9865742301 0xcba9857642301) (.B 1 8 (.S 1 5 0x86530) (.B 2
 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9786520413 0xcba9786520413) (.B 3 8 (.B 0 8 (.P 0xcba9765842301 0xcba9587642301)
 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796520413 0xcba7986520413) (.B 3 9 (.S 3
 5 0x98741) (.B 0 9 (.P 0xcba6598724031 0xcba7659831402) (.B 1 10 (.S 1 5 0xa6530) (.B 4 10 (.P 0xcb987a6520413 0xcb7a986520413) (.B
 3 10 (.S 3 5 0xa8741) (.B 0 10 (.P 0xcb965a8724031 0xcb7a659831402) (.B 1 11 (.S 1 5 0xb6530) (.B 4 11 (.P 0xca987b6520413 0xc7ba986520413)
 (.B 3 11 (.S 3 5 0xb8741) (.B 0 11 (.P 0xca965b8724031 0xc7ba659831402) (.B 1 12 (.S 1 5 0xc6530) (.B 4 12 (.P 0xba987c6520413 0x7cba986520413)
 (.B 3 12 (.S 3 5 0xc8741) (.B 0 12 (.P 0xba965c8724031 0x7cba659831402) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7
 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530))))
 (.B 7 8 (.T 3 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.H 1881184009016)) (.H 204873516672)))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210)
 (.G 5 0x86540))) (.B 5 8 (.P 0xcba9657801234 0xcba9568701234) (.H 204873516330))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G
 5 0x76540)))))))))))))))))))))) (.B 0 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796520413
 0xcba7986520413) (.B 3 9 (.P 0xcba6589724031 0xcba6759831402) (.B 0 9 (.P 0xcba6579842301 0xcba6579842301) (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a6520413 0xcb7a986520413) (.B 3 10 (.P 0xcb9658a724031 0xcb6a759831402)
 (.B 0 10 (.P 0xcb9657a842301 0xcb6a579842301) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.P 0xca987b6520413 0xc7ba986520413)
 (.B 3 11 (.P 0xca9658b724031 0xc6ba759831402) (.B 0 11 (.P 0xca9657b842301 0xc6ba579842301) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 4 12 (.P 0xba987c6520413 0x7cba986520413) (.B 3 12 (.P 0xba9658c724031 0x6cba759831402) (.B 0 12 (.P 0xba9657c842301 0x6cba579842301)
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721)))
 (.B 6 9 (.P 0xcba9785620413 0xcba9785620413) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G
 5 0x98721))) (.H 1461141009162)))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86532))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 5
 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.H 204873516654))) (.B 6 8 (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T
 6 8 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 624652995705)) (.H 204873516978)))) (.H 1460930125369)) (.H 204873516654)) (.G 5 0x86532))))
 (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76540)))))))))))))))))))))) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 4 9 (.P 0xcba8796520413 0xcba7986520413) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8
 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.H 205553759838))) (.B 6 8
 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x86530))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G
 5 0x98721))) (.H 204873516654))) (.H 204873516330))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x76540))))))))))))))) (.B
 0 7 (.P 0xcba9876520413 0xcba9876520413) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9786520413
 0xcba9786520413) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.P 0xcba9786520413 0xcba9786520413) (.B 1 9 (.S 1 5 0x96530)
 (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796520413 0xcba7986520413) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 0 9 (.P 0xcba8796520413 0xcba7986520413) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.P 0xcb987a6520413 0xcb7a986520413)
 (.B 3 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 0 10 (.P 0xcb987a6520413 0xcb7a986520413) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.P 0xca987b6520413 0xc7ba986520413) (.B 3 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 0 11 (.P 0xca987b6520413 0xc7ba986520413)
 (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.P 0xba987c6520413 0x7cba986520413) (.B 3 12 (.P 0xba987c6543210 0x7cba986543210)
 (.B 0 12 (.P 0xba987c6520413 0x7cba986520413) (.B 5 6 (.T 1 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7
 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8)
 (.H 205350204898))) (.B 6 8 (.P 0xcba9875620413 0xcba9875620413) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786520413 0xcba9786520413)
 (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.P 0xcba9875620413 0xcba9875620413) (.G 5 0x76530)))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case164 : Valid 0x800400c00900440d2006 0x3007403a06303283a8128078 := ⟨tree164, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree165 : Tree 13 :=
 (.T 2 4 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case165 : Valid 0x5000404c0090144052006 0x803a02301280a80a8038 := ⟨tree165, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree166 : Tree 13 :=
 (.P 0xcba9875610324 0xcba9875602143)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case166 : Valid 0x3000400c0290144052006 0x4803a06301280a80a8038 := ⟨tree166, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree167 : Tree 13 :=
 (.T 0 2 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case167 : Valid 0x1400400c0090144052046 0x6803a06303280a80a8038 := ⟨tree167, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree168 : Tree 13 :=
 (.P 0xcba9867543210 0xcba9867543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case168 : Valid 0x1001000400c0090144152006 0x6c03a06303280a80a8078 := ⟨tree168, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree169 : Tree 13 :=
 (.P 0xcba9857634120 0xcba9865734120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case169 : Valid 0x2001000400c0090344052006 0x1006c03a06303280a81a8078 := ⟨tree169, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree170 : Tree 13 :=
 (.T 3 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case170 : Valid 0xc001000408c0490144052006 0x3006c03a06303282a81a8078 := ⟨tree170, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree171 : Tree 13 :=
 (.P 0xcba9865731402 0xcba9857624031)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case171 : Valid 0x8801000408c0090144052086 0x7006c03a06307282a81a8078 := ⟨tree171, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree172 : Tree 13 :=
 (.P 0xcba9768543210 0xcba9687543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case172 : Valid 0x2008001000408c0090144252006 0x7806c03a06307282a81a80f8 := ⟨tree172, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree173 : Tree 13 :=
 (.P 0xcba9758634120 0xcba9685734120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case173 : Valid 0x4008001000408c0090544052006 0x2007806c03a06307282a83a80f8 := ⟨tree173, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree174 : Tree 13 :=
 (.P 0xcba9658713042 0xcba9658713042)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case174 : Valid 0x10008001000418c0090144052006 0x6007806c03a06307286a83a80f8 := ⟨tree174, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree175 : Tree 13 :=
 (.B 0 8 (.P 0xcba9765842301 0xcba9587642301) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120)
 (.B 4 9 (.P 0xcba8659713042 0xcba6958713042) (.B 3 9 (.P 0xcba7659824031 0xcba6598731402) (.B 0 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120) (.B 4 10 (.P 0xcb9865a713042 0xcb6a958713042) (.B 3 10 (.P 0xcb9765a824031 0xcb6a598731402)
 (.B 0 10 (.P 0xcb8765a942301 0xcb65a98742301) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9875b634120 0xc6ba985734120)
 (.B 4 11 (.P 0xca9865b713042 0xc6ba958713042) (.B 3 11 (.P 0xca9765b824031 0xc6ba598731402) (.B 0 11 (.P 0xca8765b942301 0xc6b5a98742301)
 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9875c634120 0x6cba985734120) (.B 4 12 (.P 0xba9865c713042 0x6cba958713042)
 (.B 3 12 (.P 0xba9765c824031 0x6cba598731402) (.B 0 12 (.P 0xba8765c942301 0x6cb5a98742301) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B
 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 6 9 (.T 5 6 9) (.B 7 9 (.T 5 7 9) (.H 625461548732))) (.B 6 9 (.B 5 10 (.B
 6 10 (.T 5 6 10) (.B 7 10 (.T 5 7 10) (.G 5 0xa7630))) (.B 6 10 (.B 9 10 (.T 6 9 10) (.G 5 0xa9532)) (.H 205350414816))) (.B 7 9
 (.B 5 10 (.B 6 10 (.T 5 6 10) (.B 7 10 (.T 5 7 10) (.G 5 0xa7630))) (.B 7 10 (.B 9 10 (.T 7 9 10) (.G 5 0xa9532)) (.H 1460930545238)))
 (.H 625461548732)))))) (.B 6 8 (.B 5 10 (.B 6 10 (.T 5 6 10) (.B 7 10 (.T 5 7 10) (.G 5 0xa7630))) (.B 6 10 (.B 8 10 (.T 6 8 10)
 (.G 5 0xa8540)) (.H 204802451131))) (.B 7 8 (.B 5 9 (.P 0xcba8967520413 0xcba8967520413) (.B 7 9 (.P 0xcba6859713042 0xcba6859713042)
 (.B 5 10 (.B 6 10 (.T 5 6 10) (.H 1880571789290)) (.B 7 10 (.B 8 10 (.T 7 8 10) (.G 5 0xa8540)) (.H 1043712985034))))) (.B 6 9 (.P
 0xcba8967520413 0xcba8967520413) (.B 7 9 (.P 0xcba8967520413 0xcba8967520413) (.H 625461548732))))))) (.B 6 7 (.B 5 8 (.B 6 8 (.T
 5 6 8) (.B 5 9 (.B 6 9 (.T 5 6 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98641))) (.B 6 9 (.P 0xcba9785634120 0xcba9785634120) (.B 7 9 (.B 8
 9 (.P 0xcba5678942301 0xcba5678942301) (.G 5 0x98641)) (.G 5 0x97532))))) (.B 6 8 (.P 0xcba7958610324 0xcba8695702143) (.B 5 9 (.B
 6 9 (.T 5 6 9) (.B 7 9 (.B 8 9 (.P 0xcba6587931402 0xcba5769824031) (.G 5 0x98641)) (.B 5 10 (.B 6 10 (.T 5 6 10) (.H 1880571789290))
 (.H 1461175021728)))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97532)) (.B 7 9 (.B 8 9 (.P 0xcba6587931402 0xcba5769824031) (.G 5 0x98641))
 (.G 5 0x97532)))))) (.B 5 8 (.P 0xcba9785634120 0xcba9785634120) (.B 6 8 (.P 0xcba7958610324 0xcba8695702143) (.B 7 8 (.B 5 9 (.B
 6 9 (.T 5 6 9) (.B 8 9 (.P 0xcba5678942301 0xcba5678942301) (.G 5 0x98641))) (.B 7 9 (.P 0xcba6587931402 0xcba5769824031) (.G 5 0x97532)))
 (.H 204908051796)))))) (.B 5 7 (.P 0xcba8967520413 0xcba8967520413) (.B 6 7 (.B 5 8 (.B 6 8 (.P 0xcba7958610324 0xcba8695702143)
 (.B 5 9 (.B 6 9 (.B 7 9 (.T 6 7 9) (.B 8 9 (.T 5 8 9) (.B 6 10 (.B 7 10 (.T 6 7 10) (.H 1043705030244)) (.H 204737774970)))) (.B
 8 9 (.T 5 8 9) (.G 5 0x98641))) (.B 7 9 (.P 0xcba6587931402 0xcba5769824031) (.G 5 0x97532)))) (.B 6 8 (.P 0xcba7958610324 0xcba8695702143)
 (.G 5 0x86540))) (.G 5 0x76530))))))))))))))))))) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120)
 (.B 4 10 (.P 0xcb9865a713042 0xcb6a958713042) (.B 3 10 (.P 0xcb9765a824031 0xcb6a598731402) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9875b634120 0xc6ba985734120) (.B 4 11 (.P 0xca9865b713042 0xc6ba958713042)
 (.B 3 11 (.P 0xca9765b824031 0xc6ba598731402) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9875c634120 0x6cba985734120)
 (.B 4 12 (.P 0xba9865c713042 0x6cba958713042) (.B 3 12 (.P 0xba9765c824031 0x6cba598731402) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B
 5 9 (.B 6 9 (.T 5 6 9) (.B 7 9 (.T 5 7 9) (.G 5 0x97630))) (.B 6 9 (.B 5 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 6 10 (.B 9 10
 (.T 6 9 10) (.G 5 0xa9530)) (.H 204738194804))) (.H 205350309840)))) (.B 6 7 (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 5 9 (.B 6 9 (.T 5 6 9)
 (.B 8 9 (.T 5 8 9) (.G 5 0x98640))) (.B 6 9 (.P 0xcba9785634120 0xcba9785634120) (.H 204738089826)))) (.B 6 8 (.P 0xcba9785634120
 0xcba9785634120) (.B 5 9 (.B 6 9 (.T 5 6 9) (.H 1880571788966)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.H 204738089826)))))
 (.B 5 8 (.P 0xcba9785634120 0xcba9785634120) (.B 6 8 (.P 0xcba9785634120 0xcba9785634120) (.B 5 9 (.B 6 9 (.T 5 6 9) (.H 1880571788966))
 (.H 1461167066506)))))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721)))
 (.B 6 9 (.P 0xcba9785634120 0xcba9785634120) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G
 5 0x98721))) (.H 204873516672)))) (.B 6 8 (.B 7 8 (.T 6 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 6 8 9) (.G 5 0x98721)))
 (.H 204802031281)) (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 204971574932)) (.G 5 0x96530)))) (.G 5 0x86540))) (.B 5 8 (.B 7 8 (.T 5 7 8) (.B
 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.H 204869539232))) (.B 6 8 (.B 5 9 (.B 6 9 (.B 7 9 (.T 5 7 9) (.B 8 9
 (.T 6 8 9) (.B 5 10 (.B 7 10 (.T 5 7 10) (.H 1043705030244)) (.H 204869539556)))) (.H 204802031281)) (.H 204869539232)) (.G 5 0x86540))))
 (.B 6 7 (.B 6 9 (.B 7 9 (.T 6 7 9) (.H 1460801717687)) (.H 204737774952)) (.G 5 0x76530)))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case175 : Valid 0x8008001000408c0890144052006 0x16007806c03a16307286a83a80f8 := ⟨tree175, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree176 : Tree 13 :=
 (.B 0 8 (.P 0xcba9867520413 0xcba9867520413) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120)
 (.B 4 9 (.P 0xcba8659713042 0xcba6958713042) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8967520413 0xcba8967520413)
 (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120) (.B 4 10 (.P 0xcb9865a713042 0xcb6a958713042) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.P 0xcb98a67520413 0xcb8a967520413) (.B 2 11 (.P 0xca9875b634120 0xc6ba985734120) (.B 4 11 (.P 0xca9865b713042 0xc6ba958713042)
 (.B 3 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 0 11 (.P 0xca98b67520413 0xc8ba967520413) (.B 2 12 (.P 0xba9875c634120 0x6cba985734120)
 (.B 4 12 (.P 0xba9865c713042 0x6cba958713042) (.B 3 12 (.P 0xba98c76543210 0x8cba976543210) (.B 0 12 (.P 0xba98c67520413 0x8cba967520413)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204738089827))) (.H 205350204864)))) (.B 6 7 (.B 5 8 (.B 6 8 (.T
 5 6 8) (.B 5 9 (.B 6 9 (.T 5 6 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B 6 9 (.B 7 9 (.T 6 7 9) (.G 5 0x97530)) (.H 204738089826))))
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.H 204737984850))) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 5 9 (.B 6 9 (.T 5 6 9) (.B 8 9 (.T
 5 8 9) (.G 5 0x98630))) (.H 1461167066506))) (.H 1461167066182)))) (.B 5 7 (.P 0xcba9867520413 0xcba9867520413) (.B 6 7 (.B 6 8 (.B
 7 8 (.T 6 7 8) (.H 1460801717669)) (.H 204737774934)) (.G 5 0x76530))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case176 : Valid 0x8001000408c0090144052006 0x1e007806c03a1630f286a83a80f8 := ⟨tree176, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree177 : Tree 13 :=
 (.B 3 7 (.P 0xcba9875634120 0xcba9875634120) (.B 0 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9758634120 0xcba9685734120)
 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9785634120 0xcba9785634120) (.B 0 8 (.P 0xcba9658742301 0xcba9658742301)
 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 3 9 (.P 0xcba8795634120 0xcba7985634120) (.B 0 9 (.P 0xcba8659742301 0xcba6958742301) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb987a5634120 0xcb7a985634120)
 (.B 0 10 (.P 0xcb9865a742301 0xcb6a958742301) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9875b634120 0xc6ba985734120)
 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca987b5634120 0xc7ba985634120) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210)
 (.B 2 12 (.P 0xba9875c634120 0x6cba985734120) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.P 0xba987c5634120 0x7cba985634120)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.G 5 0x87641))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204738089827))) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.H
 204737984852))))) (.B 6 7 (.P 0xcba9875634120 0xcba9875634120) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.B 5 9 (.B 6 9 (.T 5 6 9) (.B
 8 9 (.T 5 8 9) (.G 5 0x98630))) (.B 7 9 (.B 8 9 (.T 7 8 9) (.H 206574749903)) (.G 5 0x97532))) (.G 5 0x87641))) (.B 6 8 (.P 0xcba9875634120
 0xcba9875634120) (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.H 204737984852)))))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T
 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875634120 0xcba9875634120) (.G 5 0x96530))))
 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.H 1880575766424)) (.H 204737774936)))) (.B 6 8 (.P 0xcba9875634120
 0xcba9875634120) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721)))
 (.B 6 9 (.B 8 9 (.T 6 8 9) (.H 204738089861)) (.G 5 0x96530)))) (.B 7 8 (.T 5 7 8) (.G 5 0x87641))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.G 5 0x96530))) (.G 5 0x86530)))) (.B 6 7 (.P 0xcba9875634120 0xcba9875634120)
 (.B 5 8 (.B 6 8 (.B 5 9 (.B 6 9 (.B 8 9 (.T 5 8 9) (.B 5 10 (.B 8 10 (.T 5 8 10) (.B 9 10 (.T 5 9 10) (.G 5 0xa9821))) (.B 6 10 (.P
 0xcba9875634120 0xcba9875634120) (.G 5 0xa6530)))) (.B 8 9 (.T 5 8 9) (.H 205350309892))) (.B 6 9 (.P 0xcba9875634120 0xcba9875634120)
 (.G 5 0x96530))) (.B 5 9 (.B 6 9 (.P 0xcba8976543210 0xcba8976543210) (.B 8 9 (.T 5 8 9) (.G 5 0x98630))) (.H 204737774936))) (.B
 6 8 (.P 0xcba9875634120 0xcba9875634120) (.G 5 0x86530))))))))))))))))))))))))))))) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 2 8 (.P 0xcba9758634120 0xcba9685734120) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9785634120 0xcba9785634120)
 (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120)
 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8795634120 0xcba7985634120) (.B 0 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb987a5634120 0xcb7a985634120) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9875b634120 0xc6ba985734120)
 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca987b5634120 0xc7ba985634120) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210)
 (.B 2 12 (.P 0xba9875c634120 0x6cba985734120) (.B 4 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.P 0xba987c5634120 0x7cba985634120)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 6 9 (.P 0xcba7985634120 0xcba8795634120) (.H 204738089827))) (.H 205350204864)))) (.B 6 7 (.P 0xcba9875634120
 0xcba9875634120) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.H 204737879875)))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5
 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5 8 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875634120 0xcba9875634120) (.G 5 0x96530))))
 (.B 7 8 (.T 5 7 8) (.H 205350204898))) (.B 6 8 (.P 0xcba9875634120 0xcba9875634120) (.G 5 0x86530))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 7 8 (.T 5 7 8) (.G 5 0x87630))) (.H 204737774917))) (.B 6 7 (.P 0xcba9875634120 0xcba9875634120) (.G 5 0x76530))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case177 : Valid 0x1000400c0090144052006 0xb006c03a0e303282a81a8078 := ⟨tree177, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree178 : Tree 13 :=
 (.B 4 6 (.P 0xcba9876520413 0xcba9876520413) (.B 3 6 (.B 0 6 (.P 0xcba9875642301 0xcba9875642301) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.P 0xcba9867520413 0xcba9867520413) (.B 3 7 (.P 0xcba9857624031 0xcba9865731402)
 (.B 0 7 (.P 0xcba9856742301 0xcba9856742301) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 4 8 (.P 0xcba9768520413 0xcba9687520413) (.B 3 8 (.P 0xcba9758624031 0xcba9685731402) (.B 0 8 (.P 0xcba9756842301 0xcba9586742301)
 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.P 0xcba8769520413 0xcba6987520413)
 (.B 3 9 (.P 0xcba8759624031 0xcba6985731402) (.B 0 9 (.P 0xcba8756942301 0xcba5986742301) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 4 10 (.P 0xcb9876a520413 0xcb6a987520413) (.B 3 10 (.P 0xcb9875a624031 0xcb6a985731402) (.B 0 10 (.P 0xcb98756a42301 0xcb5a986742301)
 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.P 0xca9876b520413 0xc6ba987520413) (.B 3 11 (.P 0xca9875b624031 0xc6ba985731402)
 (.B 0 11 (.P 0xca98756b42301 0xc5ba986742301) (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 4 12 (.P 0xba9876c520413 0x6cba987520413)
 (.B 3 12 (.P 0xba9875c624031 0x6cba985731402) (.B 0 12 (.P 0xba98756c42301 0x5cba986742301) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B
 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba7985601234
 0xcba8795601234) (.H 204975552984))) (.H 1880571788318)))) (.B 6 7 (.P 0xcba9875601234 0xcba9875601234) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.H 204907528536)))) (.B 5 7 (.B 6 7 (.B 5 8 (.B 6 8 (.B 7 8 (.T 5 7 8) (.B 5 9 (.B 7 9 (.T 5 7 9) (.B 8 9 (.T 5
 8 9) (.G 5 0x98721))) (.B 6 9 (.P 0xcba9875601234 0xcba9875601234) (.G 5 0x96540)))) (.B 7 8 (.T 5 7 8) (.H 1880168764762))) (.B
 6 8 (.P 0xcba9875601234 0xcba9875601234) (.G 5 0x86540))) (.B 5 8 (.B 6 8 (.P 0xcba9786543210 0xcba9786543210) (.B 7 8 (.T 5 7 8)
 (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976543210 0xcba8976543210) (.B 6 9 (.P 0xcba7985601234 0xcba8795601234) (.G 5 0x96540)))
 (.G 5 0x86540)))) (.B 6 7 (.P 0xcba9875601234 0xcba9875601234) (.G 5 0x76540)))))))))))))))))))))))))))))))) (.B 0 6 (.P 0xcba9875631402
 0xcba9875624031) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.P 0xcba9867520413
 0xcba9867520413) (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.P 0xcba9865731402 0xcba9857624031) (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.P 0xcba9768520413 0xcba9687520413) (.B 3 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 0 8 (.P 0xcba9765831402 0xcba9587624031) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 4 9 (.P 0xcba8769520413 0xcba6987520413) (.B 3 9 (.P 0xcba8769543210 0xcba6987543210) (.B 0 9 (.P 0xcba8765931402
 0xcba5987624031) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.P 0xcb9876a520413 0xcb6a987520413) (.B 3 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 0 10 (.P 0xcb98765a31402 0xcb5a987624031) (.B 2 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.P 0xca9876b520413
 0xc6ba987520413) (.B 3 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 0 11 (.P 0xca98765b31402 0xc5ba987624031) (.B 2 12 (.P 0xba9876c543210
 0x6cba987543210) (.B 4 12 (.P 0xba9876c520413 0x6cba987520413) (.B 3 12 (.P 0xba9876c543210 0x6cba987543210) (.B 0 12 (.P 0xba98765c31402
 0x5cba987624031) (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.G 5 0x87621))) (.B 6 8 (.B 5
 9 (.P 0xcba8976520413 0xcba8976520413) (.B 6 9 (.B 8 9 (.T 6 8 9) (.G 5 0x98530)) (.H 204738089827))) (.H 205350204864)))) (.B 6
 7 (.B 5 8 (.P 0xcba9786520413 0xcba9786520413) (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.H 204737984850))) (.B 5 8 (.P 0xcba9786520413
 0xcba9786520413) (.H 204737879875)))) (.B 5 7 (.P 0xcba9867520413 0xcba9867520413) (.B 6 7 (.B 5 8 (.P 0xcba9768520413 0xcba9687520413)
 (.B 6 8 (.B 7 8 (.T 6 7 8) (.G 5 0x87530)) (.G 5 0x86530))) (.G 5 0x76530))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case178 : Valid 0x400c0090044052006 0x1803a02301281a80a8038 := ⟨tree178, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree179 : Tree 13 :=
 (.B 2 5 (.P 0xcba9876534120 0xcba9876534120) (.B 4 5 (.P 0xcba9876513042 0xcba9876513042) (.B 3 5 (.P 0xcba9876524031 0xcba9876531402)
 (.B 0 5 (.P 0xcba9876542301 0xcba9876542301) (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875634120 0xcba9875634120)
 (.B 4 6 (.P 0xcba9875613042 0xcba9875613042) (.B 3 6 (.P 0xcba9875624031 0xcba9875631402) (.B 0 6 (.P 0xcba9875642301 0xcba9875642301)
 (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P 0xcba9865734120 0xcba9857634120) (.B 4 7 (.P 0xcba9865713042 0xcba9857613042)
 (.B 3 7 (.P 0xcba9865724031 0xcba9857631402) (.B 0 7 (.P 0xcba9865742301 0xcba9857642301) (.B 1 8 (.P 0xcba9765843210 0xcba9587643210)
 (.B 2 8 (.P 0xcba9765834120 0xcba9587634120) (.B 4 8 (.P 0xcba9765813042 0xcba9587613042) (.B 3 8 (.P 0xcba9765824031 0xcba9587631402)
 (.B 0 8 (.P 0xcba9765842301 0xcba9587642301) (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8765934120 0xcba5987634120)
 (.B 4 9 (.P 0xcba8765913042 0xcba5987613042) (.B 3 9 (.P 0xcba8765924031 0xcba5987631402) (.B 0 9 (.P 0xcba8765942301 0xcba5987642301)
 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98765a34120 0xcb5a987634120) (.B 4 10 (.P 0xcb98765a13042 0xcb5a987613042)
 (.B 3 10 (.P 0xcb98765a24031 0xcb5a987631402) (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301) (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210)
 (.B 2 11 (.P 0xca98765b34120 0xc5ba987634120) (.B 4 11 (.P 0xca98765b13042 0xc5ba987613042) (.B 3 11 (.P 0xca98765b24031 0xc5ba987631402)
 (.B 0 11 (.P 0xca98765b42301 0xc5ba987642301) (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.P 0xba98765c34120 0x5cba987634120)
 (.B 4 12 (.P 0xba98765c13042 0x5cba987613042) (.B 3 12 (.P 0xba98765c24031 0x5cba987631402) (.B 0 12 (.P 0xba98765c42301 0x5cba987642301)
 (.B 5 6 (.B 5 7 (.B 6 7 (.T 5 6 7) (.B 5 8 (.B 6 8 (.T 5 6 8) (.B 7 8 (.T 5 7 8) (.G 5 0x87621))) (.B 6 8 (.B 5 9 (.P 0xcba8976502143
 0xcba8976510324) (.B 6 9 (.P 0xcba7985602143 0xcba8795610324) (.H 204738089827))) (.H 205350204864)))) (.B 6 7 (.P 0xcba9875610324
 0xcba9875602143) (.B 5 8 (.P 0xcba9786510324 0xcba9786502143) (.H 204737879875)))) (.B 5 7 (.P 0xcba9867543210 0xcba9867543210) (.B
 6 7 (.P 0xcba9857643210 0xcba9865743210) (.G 5 0x76521)))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case179 : Valid 0xc0090044012006 0x40030028028068018 := ⟨tree179, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree180 : Tree 13 :=
 (.B 4 5 (.T 2 4 5) (.B 3 5 (.T 1 3 5) (.B 0 5 (.T 0 1 5) (.G 4 0x5430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case180 : Valid 0xc00400100c4052006 0xb00a8028028018 := ⟨tree180, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree181 : Tree 13 :=
 (.T 1 3 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case181 : Valid 0x340240110044052006 0x800b00a80a8028018 := ⟨tree181, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree182 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case182 : Valid 0x260240010044052026 0x1800b01a80a8028018 := ⟨tree182, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree183 : Tree 13 :=
 (.P 0xcba9875643210 0xcba9875643210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case183 : Valid 0x1802402400101440d2006 0x1a00b01a80a8028038 := ⟨tree183, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree184 : Tree 13 :=
 (.T 1 3 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case184 : Valid 0x6802406402100440d2006 0x1001a00b01a81a8028038 := ⟨tree184, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree185 : Tree 13 :=
 (.T 0 1 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case185 : Valid 0x4c02406400100440d2046 0x3001a00b03a81a8028038 := ⟨tree185, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree186 : Tree 13 :=
 (.S 1 5 0x76530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case186 : Valid 0x1004802406400100441d2006 0x3401a00b03a81a8028078 := ⟨tree186, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree187 : Tree 13 :=
 (.T 2 4 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case187 : Valid 0xa00480240e400102440d2006 0x1003401a00b03a81a8128078 := ⟨tree187, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree188 : Tree 13 :=
 (.T 0 2 7)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case188 : Valid 0x6804802406404102440d2086 0x9003401a08b03a81a8128078 := ⟨tree188, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree189 : Tree 13 :=
 (.S 1 5 0x86530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case189 : Valid 0x2006004802406404102442d2006 0x9803401a08b03a81a81280f8 := ⟨tree189, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree190 : Tree 13 :=
 (.B 4 8 (.T 2 4 8) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.S 2 5 0x98740) (.B 4 9 (.B 3 9 (.B 0 9 (.B 1 10
 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa8740) (.B 4 10 (.B 3 10 (.B 4 11 (.S 4 6 0xba9652) (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.B 4
 12 (.S 4 6 0xca9652) (.B 3 12 (.S 3 6 0xca9871) (.B 0 12 (.S 0 5 0xcb921) (.G 4 0xc430)))) (.G 4 0xb430)))) (.B 0 10 (.B 4 11 (.S
 4 6 0xba9652) (.B 3 11 (.B 4 12 (.S 4 6 0xca9652) (.B 3 12 (.S 3 6 0xcb9871) (.B 0 12 (.S 0 5 0xca921) (.G 4 0xc430)))) (.B 0 11
 (.S 0 5 0xba921) (.G 4 0xb430)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.B 3 10 (.P 0xcba9657834120
 0xcba9568734120) (.B 0 10 (.B 4 11 (.P 0xcab9785643210 0xcab9785643210) (.B 3 11 (.P 0xcab9567834120 0xcab9567834120) (.B 0 11 (.S
 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 5 0xa8740) (.B 4 10 (.B 3 10 (.B 0 10 (.P
 0xcb9a785643210 0xcb9a785643210) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 5 0xb8740) (.B 4 11 (.S 4 6 0xba9652) (.B 3 11 (.S 3 6
 0xba9871) (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 5 0xc8740) (.B 4 12 (.S 4 6 0xca9652) (.B 3 12 (.S 3 6 0xca9871) (.B 5 6 (.T 1
 5 6) (.B 5 7 (.B 6 7 (.B 5 8 (.B 5 11 (.S 5 5 0xb8741) (.B 6 11 (.B 5 12 (.S 5 5 0xc8741) (.B 6 12 (.S 6 5 0xcb741) (.G 5 0xc6532)))
 (.G 5 0xb6532))) (.B 6 8 (.P 0xcba9875643210 0xcba9875643210) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.B 8 9 (.T 3 8 9) (.B 5 10 (.T
 4 5 10) (.B 6 10 (.T 4 6 10) (.B 8 10 (.T 3 8 10) (.B 9 10 (.T 3 9 10) (.G 6 0xa98650)))))))))) (.B 5 8 (.P 0xcba9658734120 0xcba9658734120)
 (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.B 5 10 (.T 4 5 10) (.B 8 10 (.T
 3 8 10) (.B 9 10 (.T 3 9 10) (.H 204881705106))))))))))) (.B 6 7 (.P 0xcba9875643210 0xcba9875643210) (.B 5 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 6 8 (.P 0xcba9785643210 0xcba9785643210) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.B 7 9 (.T
 3 7 9) (.B 8 9 (.T 3 8 9) (.G 6 0x987650)))))))))))))))))))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6532)))))
 (.B 3 10 (.P 0xcba9658734120 0xcba9658734120) (.B 0 10 (.B 4 11 (.P 0xcab9876543210 0xcab9876543210) (.B 3 11 (.P 0xcab9658734120
 0xcab9658734120) (.B 0 11 (.B 4 12 (.P 0xbac9876543210 0xacb9876543210) (.B 3 12 (.P 0xbac9658734120 0xacb9658734120) (.B 0 12 (.S
 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430))))))) (.B 5 6 (.T 1 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5
 0x96532))))) (.B 3 9 (.P 0xcba9658734120 0xcba9658734120) (.B 0 9 (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.P 0xcb9a658734120
 0xcb9a658734120) (.B 0 10 (.B 4 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.P 0xca9b658734120 0xc9ba658734120) (.B 0 11 (.S
 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430))))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case190 : Valid 0x4006004802406404106440d2006 0x2009803401a08b03a81a83280f8 := ⟨tree190, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree191 : Tree 13 :=
 (.B 4 8 (.B 3 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 3 9 (.B 1 10 (.S 1 5 0xa6530) (.B
 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.S 4 6 0xa98652) (.B 3 10 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3
 8 9) (.B 7 10 (.T 3 7 10) (.B 8 10 (.T 3 8 10) (.H 626720105996)))))) (.B 0 10 (.B 4 11 (.S 4 6 0xb98652) (.B 3 11 (.P 0xcab9875643210
 0xcab9875643210) (.B 0 11 (.B 4 12 (.S 4 6 0xc98652) (.B 3 12 (.P 0xbac9875643210 0xacb9875643210) (.B 0 12 (.S 0 5 0xcba21) (.G
 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430)))))) (.B 5 6 (.T 1 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96532))))) (.B
 3 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10
 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.B 7 10 (.T 3 7 10) (.B 8 10 (.T 3 8 10) (.H 626107885982)))))) (.B 0 10
 (.B 4 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.P 0xcab9875643210 0xcab9875643210) (.B 0 11 (.B 4 12 (.P 0xba9c876543210
 0x9cba876543210) (.B 3 12 (.P 0xbac9875643210 0xacb9875643210) (.B 0 12 (.S 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4
 0xa430)))))) (.B 0 9 (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.P 0xcb9a875643210 0xcb9a875643210) (.B 0 10 (.B 4 11
 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.P 0xca9b875643210 0xc9ba875643210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G
 4 0xa430)))) (.G 4 0x9430)))))) (.B 5 6 (.T 1 5 6) (.B 5 8 (.T 4 5 8) (.B 6 8 (.T 4 6 8) (.G 5 0x86532))))) (.B 3 8 (.B 0 8 (.B 1
 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 1 10 (.S
 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.B 4 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.B 4 12 (.P 0xba98c76543210 0x8cba976543210) (.B 3 12 (.S 3 6 0xca9871) (.B
 0 12 (.S 0 5 0xcb821) (.G 4 0xc430)))) (.G 4 0xb430)))) (.B 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xcab9875643210
 0xcab9875643210) (.B 0 11 (.S 0 5 0xba821) (.G 4 0xb430)))) (.G 4 0xa430)))))) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb9a875643210 0xcb9a875643210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 1 9 (.S 1 5 0x96530)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 0 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98740))))) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb9a875643210 0xcb9a875643210) (.B 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca9b875643210
 0xc9ba875643210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430))))))) (.B 0 8 (.B 4 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 3 9 (.P 0xcba8975643210 0xcba8975643210) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P
 0xcb98a75643210 0xcb8a975643210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case191 : Valid 0x6004802406404102440d2006 0x6009803401a08b03a85a83280f8 := ⟨tree191, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree192 : Tree 13 :=
 (.B 0 7 (.T 0 2 7) (.G 4 0x7430))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case192 : Valid 0x2004802406400102440d2006 0xd003401a08b07a81a8128078 := ⟨tree192, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree193 : Tree 13 :=
 (.B 4 7 (.B 3 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 3 8 (.B 1 9 (.S 1 5 0x96530) (.B
 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.S 4 6 0x987652) (.B 3 9 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8
 9) (.G 5 0x98721)))) (.B 0 9 (.B 4 10 (.S 4 6 0xa87652) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4 11 (.S 4 6 0xb87652)
 (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B
 5 6 (.T 1 5 6) (.B 5 8 (.T 4 5 8) (.B 6 8 (.T 4 6 8) (.G 5 0x86532))))) (.B 3 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G
 5 0x98721)))) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4
 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430))))
 (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.G
 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76532))))) (.B
 3 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B
 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 7 8 (.T
 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721)))) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P
 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case193 : Valid 0x4802406400100440d2006 0x3003401a00b03a83a8128078 := ⟨tree193, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree194 : Tree 13 :=
 (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.G 4 0x6430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case194 : Valid 0x802402400100440d2006 0x5001a04b01a81a8028038 := ⟨tree194, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree195 : Tree 13 :=
 (.B 4 6 (.T 2 4 6) (.B 3 6 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9857634120 0xcba9865734120)
 (.B 4 7 (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9758634120 0xcba9685734120) (.B 4 8 (.B 3 8 (.B 1 9
 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120) (.B 4 9 (.B 3 9 (.B 4 10 (.S 4 6 0xa98752) (.B
 3 10 (.S 3 6 0xa98761) (.B 0 10 (.B 4 11 (.S 4 6 0xb98752) (.B 3 11 (.S 3 6 0xb98761) (.B 0 11 (.B 4 12 (.S 4 6 0xc98752) (.B 3 12
 (.S 3 6 0xc98761) (.B 0 12 (.S 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 5 7 (.T 4 5 7) (.B 5 8 (.T 4 5
 8) (.B 7 8 (.T 3 7 8) (.B 5 9 (.T 4 5 9) (.B 7 9 (.T 4 7 9) (.H 1044794466960))))))) (.B 3 9 (.P 0xcba9875634120 0xcba9875634120)
 (.B 0 9 (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.P 0xcb9a875634120 0xcb9a875634120) (.B 0 10 (.B 4 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 3 11 (.P 0xca9b875634120 0xc9ba875634120) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4
 0x9430)))))) (.B 0 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120) (.B 4 9 (.B 5 7 (.T
 4 5 7) (.B 5 8 (.T 4 5 8) (.B 7 8 (.T 4 7 8) (.B 5 9 (.T 4 5 9) (.B 7 9 (.T 4 7 9) (.H 1044182246946)))))) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120) (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.B 4 11 (.P
 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.S 3 6 0xba9761) (.B 0 11 (.B 4 12 (.P 0xba9c876543210 0x9cba876543210) (.B 3 12 (.S 3
 6 0xca9761) (.B 0 12 (.S 0 5 0xcb821) (.G 4 0xc430)))) (.G 4 0xb430)))) (.B 0 10 (.B 4 11 (.P 0xca9b876543210 0xc9ba876543210) (.B
 3 11 (.P 0xcab9876543210 0xcab9876543210) (.B 0 11 (.S 0 5 0xba821) (.G 4 0xb430)))) (.G 4 0xa430)))))) (.B 0 9 (.B 4 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B
 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120) (.B 4 9 (.B 5 7 (.T 4 5 7) (.B 5 8 (.T 4 5
 8) (.B 7 8 (.T 4 7 8) (.B 5 9 (.T 4 5 9) (.B 7 9 (.T 4 7 9) (.H 1044182246946)))))) (.B 3 9 (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 3 10 (.P 0xcb8a975634120 0xcb98a75634120) (.B 0 10 (.B 4 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.P 0xca8b975634120
 0xc9b8a75634120) (.B 0 11 (.B 4 12 (.P 0xba9c876543210 0x9cba876543210) (.B 3 12 (.P 0xba8c975634120 0x9cb8a75634120) (.B 0 12 (.S
 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 0 9 (.B 4 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 3 10 (.P
 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))))) (.B 3 8 (.P 0xcba9875634120 0xcba9875634120) (.B
 0 8 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8975634120 0xcba8975634120) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 3 10 (.P 0xcb98a75634120 0xcb8a975634120) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4
 0x8430)))))) (.B 0 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9758634120 0xcba9685734120) (.B 4 8 (.B 3 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 5 7 (.T 4 5 7) (.B 5 8 (.T 4 5 8) (.B 7 8 (.T 4 7 8) (.G 5 0x87532))))) (.B 3 8 (.B 1 9 (.P
 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8759634120 0xcba6985734120) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3
 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9875a634120 0xcb6a985734120) (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.S 3 6 0xba9861) (.B 0 11 (.B 4 12 (.P 0xba98c76543210 0x8cba976543210)
 (.B 3 12 (.S 3 6 0xca9861) (.B 0 12 (.S 0 5 0xcb721) (.G 4 0xc430)))) (.G 4 0xb430)))) (.B 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 3 11 (.P 0xcab9876543210 0xcab9876543210) (.B 0 11 (.S 0 5 0xba721) (.G 4 0xb430)))) (.G 4 0xa430)))))) (.B 0 9 (.B 4 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9721) (.G 4 0xa430)))) (.G 4 0x9430))))))
 (.B 0 8 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.S 0 5 0x98721) (.G 4
 0x9430)))) (.G 4 0x8430)))))) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9758634120 0xcba9685734120) (.B 4 8 (.B
 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.P 0xcba9786543210 0xcba9786543210) (.B 5 7 (.T 4 5 7) (.B 5 8 (.T 4 5 8) (.B 7
 8 (.T 4 7 8) (.G 5 0x87530)))))) (.B 3 8 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba7985634120 0xcba8795634120)
 (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb97a85634120 0xcb8a795634120) (.B 0 10 (.B 4 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 3 11 (.P 0xca97b85634120 0xc8ba795634120) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4
 0x9430)))) (.B 0 8 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430))))
 (.G 4 0x8430)))))))) (.B 3 7 (.P 0xcba9875634120 0xcba9875634120) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P
 0xcba9785634120 0xcba9785634120) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8795634120 0xcba7985634120)
 (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430))))))) (.B 0 6 (.T 0 2 6) (.G 4 0x6430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case195 : Valid 0x100240240010144052006 0x801a00b01a80a80a8038 := ⟨tree195, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree196 : Tree 13 :=
 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 3 7 (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2
 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.S 4 6 0x987652) (.B 3 9 (.B 4 10 (.S 4 6 0xa87652) (.B 3 10 (.S 3 6 0xa98761) (.B
 0 10 (.B 4 11 (.S 4 6 0xb87652) (.B 3 11 (.S 3 6 0xb98761) (.B 0 11 (.B 4 12 (.S 4 6 0xc87652) (.B 3 12 (.S 3 6 0xc98761) (.B 0 12
 (.S 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 0 9 (.B 4 10 (.S 4 6 0xa87652) (.B 3 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 0 10 (.B 4 11 (.S 4 6 0xb87652) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G
 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 3 6 7) (.B 5 8 (.T 4 5 8) (.B
 6 8 (.T 4 6 8) (.H 1044182141934))))))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.S 3 6 0xa98761) (.B
 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.S 3 6 0xb98761) (.B 0 11 (.B 4 12 (.P 0xba98c76543210 0x8cba976543210)
 (.B 3 12 (.S 3 6 0xc98761) (.B 0 12 (.S 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P
 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B
 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5
 7) (.B 6 7 (.T 4 6 7) (.B 5 8 (.T 4 5 8) (.B 6 8 (.T 4 6 8) (.H 1043569921920)))))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 6 8 (.T 3 6 8) (.B 6 9 (.T
 3 6 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98621)))) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 0 10 (.B 4 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G
 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.B 4 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S
 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430))))))) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P
 0xcba9768543210 0xcba9687543210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.S 3 6 0xa98761) (.B 0 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xb98761) (.B 0 11 (.B 4 12 (.P
 0xba987c6543210 0x7cba986543210) (.B 3 12 (.S 3 6 0xc98761) (.B 0 12 (.S 0 5 0xcba21) (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430))))
 (.B 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4 11 (.P 0xca987b6543210
 0xc7ba986543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4
 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430))))
 (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B
 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G
 4 0x8430)))) (.G 4 0x7430))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case196 : Valid 0x600240640210044052006 0x1801a00b01a81a80a8038 := ⟨tree196, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree197 : Tree 13 :=
 (.B 0 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 3 7 (.P 0xcba9867543210
 0xcba9867543210) (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76532))))) (.B 3 7 (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.B 4 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.B 4 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.S 3
 6 0xca9871) (.B 0 12 (.S 0 5 0xcb621) (.G 4 0xc430)))) (.G 4 0xb430)))) (.B 0 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B
 3 11 (.P 0xcab9876543210 0xcab9876543210) (.B 0 11 (.S 0 5 0xba621) (.G 4 0xb430)))) (.G 4 0xa430)))))) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9621) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B
 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.S 0 5 0x98621) (.G 4 0x9430))))
 (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.S
 0 5 0x87621) (.G 4 0x8430)))) (.G 4 0x7430)))))) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 4 7 (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.P 0xcba9867543210 0xcba9867543210) (.B 5 6 (.T 4 5 6) (.B 5 7 (.T
 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76530)))))) (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.B 7 8 (.T 3 7 8) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 5 0x98721)))) (.B
 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 4 11 (.P 0xca987b6543210
 0xc7ba986543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4
 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430))))
 (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B
 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G
 4 0x8430)))) (.G 4 0x7430)))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case197 : Valid 0x400240640010044052006 0x3801a00b03a81a80a8038 := ⟨tree197, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree198 : Tree 13 :=
 (.B 3 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 3 9 (.B 4 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 3 10 (.S 3 6 0xa98761) (.B 0 10 (.B 4 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 3 11 (.S 3 6 0xb98761) (.B 0 11 (.B 4 12 (.P 0xba9876c543210 0x6cba987543210) (.B 3 12 (.S 3 6 0xc98761) (.B 0 12 (.S 0 5 0xcba21)
 (.G 4 0xc430)))) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 0 9 (.B 4 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 3 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 0 10 (.B 4 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S
 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430)))))) (.B 0 6 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 0 8 (.S 0 5 0x87621) (.G 4 0x8430)))) (.G 4 0x7430)))) (.G 4 0x6430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case198 : Valid 0x240240010044052006 0x5801a04b01a81a80a8038 := ⟨tree198, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree199 : Tree 13 :=
 (.B 3 5 (.T 1 3 5) (.B 0 5 (.T 0 1 5) (.G 4 0x5430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case199 : Valid 0x40040010044052006 0x2802b00a80a8028018 := ⟨tree199, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree200 : Tree 13 :=
 (.P 0xcba9876534120 0xcba9876534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case200 : Valid 0x800400100c4012006 0x400b00a8028068018 := ⟨tree200, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree201 : Tree 13 :=
 (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875634120 0xcba9875634120) (.B 4 6 (.B 3 6 (.B 1 7 (.P 0xcba9865743210
 0xcba9857643210) (.B 2 7 (.P 0xcba9865734120 0xcba9857634120) (.B 4 7 (.B 5 6 (.T 3 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G
 5 0x76521)))) (.B 3 7 (.P 0xcba9876534120 0xcba9876534120) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786534120
 0xcba9786534120) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796534120 0xcba7986534120) (.B 0 9 (.S 0
 5 0x98721) (.G 4 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430)))))) (.B 0 6 (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P
 0xcba9865734120 0xcba9857634120) (.B 4 7 (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76521)))) (.B 3 7 (.B 1
 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9765834120 0xcba9587634120) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8765934120 0xcba5987634120) (.B 4 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 3 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.S 3 6 0xa98751) (.B 0 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 3 11 (.S 3 6 0xb98751) (.B 0 11 (.S 0 5 0xba621) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9621) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.S 0 5 0x98621) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B 0
 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.S 0 5 0x87621) (.G 4 0x8430))))
 (.G 4 0x7430)))))) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P 0xcba9865734120 0xcba9857634120) (.B 4 7 (.B 5 6 (.T
 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76521)))) (.B 3 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9687534120
 0xcba9768534120) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8697534120 0xcba7968534120) (.B 0 9 (.B 4
 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb986a7534120 0xcb7a968534120) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430))))
 (.G 4 0x9430)))) (.G 4 0x8430)))) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.S 0 5 0x98721) (.G 4
 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430)))))))) (.B 3 6 (.P 0xcba9876534120 0xcba9876534120) (.B 0 6 (.B 4 7 (.P 0xcba9867543210
 0xcba9867543210) (.B 3 7 (.P 0xcba9867534120 0xcba9867534120) (.B 0 7 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.P 0xcba9768534120
 0xcba9687534120) (.B 0 8 (.S 0 5 0x87621) (.G 4 0x8430)))) (.G 4 0x7430)))) (.G 4 0x6430))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case201 : Valid 0x300240110044012006 0xc00b00a80a8068018 := ⟨tree201, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree202 : Tree 13 :=
 (.B 0 5 (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875634120 0xcba9875634120) (.B 4 6 (.B 1 7 (.P 0xcba9865743210
 0xcba9857643210) (.B 2 7 (.P 0xcba9865734120 0xcba9857634120) (.B 4 7 (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G
 5 0x76521)))) (.B 3 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9765834120 0xcba9587634120) (.B 4 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8765934120 0xcba5987634120) (.B 4 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 3 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98765a34120 0xcb5a987634120) (.B 4 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.B 4
 12 (.P 0xba987c6543210 0x7cba986543210) (.B 3 12 (.S 3 6 0xca9871) (.B 0 12 (.S 0 5 0xcb521) (.G 4 0xc430)))) (.G 4 0xb430)))) (.B
 0 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P 0xcab9876543210 0xcab9876543210) (.B 0 11 (.S 0 5 0xba521) (.G 4
 0xb430)))) (.G 4 0xa430)))))) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 0 10 (.S 0 5 0xa9521) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 0 9 (.S 0 5 0x98521) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.S 0 5 0x87521) (.G 4 0x8430)))) (.G 4 0x7430)))))) (.B 3 6 (.B 1 7 (.P 0xcba9865743210
 0xcba9857643210) (.B 2 7 (.P 0xcba9865734120 0xcba9857634120) (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.B 1 8 (.P 0xcba9765843210
 0xcba9587643210) (.B 2 8 (.P 0xcba9765834120 0xcba9587634120) (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.B 1 9 (.P 0xcba8765943210
 0xcba5987643210) (.B 2 9 (.P 0xcba8765934120 0xcba5987634120) (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.B 4 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 3 10 (.S 3 6 0xa98761) (.B 0 10 (.B 4 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 3 11 (.S 3 6 0xb98761) (.B
 0 11 (.S 0 5 0xba521) (.G 4 0xb430)))) (.G 4 0xa430)))) (.B 0 9 (.B 4 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 3 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 0 10 (.S 0 5 0xa9521) (.G 4 0xa430)))) (.G 4 0x9430)))))) (.B 0 8 (.B 4 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.S 0 5 0x98521) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B 0 7 (.B 4 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.S 0 5 0x87521) (.G 4 0x8430)))) (.G 4 0x7430)))))) (.B 0
 6 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.S 0 5 0x76521) (.G 4 0x7430))))
 (.G 4 0x6430)))))) (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875634120 0xcba9875634120) (.B 4 6 (.B 3 6 (.P
 0xcba9875634120 0xcba9875634120) (.B 0 6 (.P 0xcba9875643210 0xcba9875643210) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2
 7 (.P 0xcba9865734120 0xcba9857634120) (.B 4 7 (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76521)))) (.B 3 7
 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9765834120 0xcba9587634120) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba6598734120 0xcba7659834120) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 3 10 (.P 0xcb965a8734120 0xcb7a659834120) (.B 0 10 (.B 4 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 3 11 (.P
 0xca965b8734120 0xc7ba659834120) (.B 0 11 (.S 0 5 0xba921) (.G 4 0xb430)))) (.G 4 0xa430)))) (.G 4 0x9430)))) (.B 0 8 (.B 4 9 (.P
 0xcba8796543210 0xcba7986543210) (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.B 4 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 3 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 0 10 (.S 0 5 0xa9821) (.G 4 0xa430)))) (.G 4 0x9430)))) (.G 4 0x8430)))))) (.B
 0 7 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.P 0xcba9786543210 0xcba9786543210) (.B 0 8 (.B 4 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 3 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430))))))))
 (.B 3 6 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.P 0xcba9857634120 0xcba9865734120) (.B 0 7 (.B 4 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 3 8 (.P 0xcba9758634120 0xcba9685734120) (.B 0 8 (.B 4 9 (.P 0xcba8769543210 0xcba6987543210) (.B 3 9 (.P 0xcba8759634120
 0xcba6985734120) (.B 0 9 (.S 0 5 0x98721) (.G 4 0x9430)))) (.G 4 0x8430)))) (.G 4 0x7430)))) (.B 0 6 (.B 4 7 (.P 0xcba9867543210
 0xcba9867543210) (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 3 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 0 8 (.S 0 5 0x87621) (.G 4 0x8430)))) (.G 4 0x7430)))) (.G 4 0x6430)))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case202 : Valid 0x200240010044012006 0x1c00b01a80a8068018 := ⟨tree202, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree203 : Tree 13 :=
 (.B 3 5 (.P 0xcba9876534120 0xcba9876534120) (.B 0 5 (.B 4 6 (.P 0xcba9875643210 0xcba9875643210) (.B 3 6 (.P 0xcba9875634120 0xcba9875634120)
 (.B 0 6 (.B 4 7 (.P 0xcba9865743210 0xcba9857643210) (.B 3 7 (.P 0xcba9865734120 0xcba9857634120) (.B 0 7 (.S 0 5 0x76521) (.G 4
 0x7430)))) (.G 4 0x6430)))) (.G 4 0x5430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case203 : Valid 0x40010044012006 0x2c02b00a80a8068018 := ⟨tree203, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree204 : Tree 13 :=
 (.P 0xcba9876542301 0xcba9876542301)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case204 : Valid 0x80090004012006 0x70028068028018 := ⟨tree204, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree205 : Tree 13 :=
 (.T 1 3 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case205 : Valid 0x3c0200110084052006 0xf00a8068028018 := ⟨tree205, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree206 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case206 : Valid 0x2e0200010084052026 0x1000f01a8068028018 := ⟨tree206, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree207 : Tree 13 :=
 (.B 4 6 (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.B 1 7 (.S 1 5 0x76530) (.B 2 7 (.B 4 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.B 1 9 (.S
 1 5 0x96530) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530)
 (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 6 0xc87650) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421))))
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 3 7 (.B 0 7
 (.T 0 2 7) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1
 5 0x96530) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 3 9 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 3
 10 (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.S 0 5 0xba921) (.B
 5 6 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5
 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.B 7 10
 (.T 3 7 10) (.B 8 10 (.T 3 8 10) (.G 6 0xa87650)))))))))))) (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11
 (.B 3 11 (.P 0xcab9786543210 0xcab9786543210) (.B 0 11 (.S 0 5 0xba921) (.B 5 6 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6
 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421))))
 (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5
 9) (.B 6 9 (.T 4 6 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 6 0x987650)))))))))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10
 (.S 2 6 0xa87650) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xb87650)
 (.B 4 11 (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.B 5 6 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11
 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530))))))
 (.G 4 0xa421)))) (.B 5 6 (.T 1 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96530)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8)
 (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B
 4 11 (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8
 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1
 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210
 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421))))))
 (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.G 4 0x6430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case207 : Valid 0x1802c02000101840d2006 0x1200f01a8068028038 := ⟨tree207, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree208 : Tree 13 :=
 (.T 1 3 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case208 : Valid 0x6802c06002100840d2006 0x1001200f01a8168028038 := ⟨tree208, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree209 : Tree 13 :=
 (.T 0 1 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case209 : Valid 0x4c02c06000100840d2046 0x3001200f03a8168028038 := ⟨tree209, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree210 : Tree 13 :=
 (.S 1 5 0x76530)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case210 : Valid 0x1004802c06000100841d2006 0x3401200f03a8168028078 := ⟨tree210, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree211 : Tree 13 :=
 (.B 4 7 (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.S 2 6 0xa98750) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xb98750) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530) (.B 2
 12 (.S 2 6 0xc98750) (.B 4 12 (.S 4 7 0xcba8765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530)
 (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B
 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1 5 0x96530) (.B
 2 9 (.B 4 9 (.P 0xcba8976543210 0xcba8976543210) (.B 3 9 (.B 0 9 (.T 0 2 9) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.S 2 6 0xa98750)
 (.B 4 10 (.B 3 10 (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xb98750) (.B 4 11 (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.B
 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 6 0xc98750) (.B 4 12 (.B 3 12 (.S 3 6 0xca9871) (.B 0 12 (.S 0 5 0xcba21) (.B 5 6 (.T 1 5 6)
 (.B 5 12 (.T 4 5 12) (.B 6 12 (.T 4 6 12) (.G 5 0xc6530)))))) (.G 4 0xc421)))) (.B 5 6 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T
 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 4 6 7) (.B 5 8 (.T 2 5 8) (.B 7 8
 (.T 2 7 8) (.B 5 9 (.T 2 5 9) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.B 6 10 (.T 4 6 10) (.B 7 10 (.T 3 7 10) (.B 8 10 (.T 3 8 10)
 (.H 204881494884))))))))))))) (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xb98750) (.B 4 11 (.B 3 11 (.P 0xcab9876543210
 0xcab9876543210) (.B 0 11 (.B 6 10 (.T 4 6 10) (.B 6 11 (.T 4 6 11) (.B 10 11 (.T 0 10 11) (.G 5 0xba632)))) (.B 5 6 (.T 1 5 6) (.B
 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4
 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421))))) (.B 0 9 (.T 0 2 9) (.G 4 0x9430)))) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530)
 (.B 2 12 (.P 0xba9c876543210 0x9cba876543210) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B
 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2
 7) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76530)))))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.S 1 5 0x86530)
 (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.B 4 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 0 9 (.T 0 2 9) (.B 7 8 (.T 2 7 8) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.G 5 0x98740)))))) (.B 4 9 (.B 3 9
 (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2
 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 3 11 (.S 3 6 0xba9871) (.B 0 11 (.P 0xc8765ab942301 0xc675ba9842301) (.B 5 6
 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 0 10 (.B 1 11 (.S 1 5 0xb6530) (.B
 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 3 11 (.P 0xc8765ba942301 0xc765ba9842301) (.B 0 11 (.S 0 5 0xba921) (.B 5
 6 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10)
 (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421)))) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 4 10 (.B 3 10 (.B 0 10 (.P 0xcb9a786543210 0xcb9a786543210) (.B 5 7 (.T 2 5 7) (.B 5 8 (.T 2 5 8) (.B 7 8 (.T 2 7 8) (.B 5 9
 (.T 4 5 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.B 5 10 (.T 4 5 10) (.B 7 10 (.T 3 7 10) (.B 8 10 (.T 3 8 10) (.B 9 10 (.T 3 9
 10) (.G 6 0xa98750)))))))))))) (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 6 9 (.T 4 6 9)
 (.B 6 10 (.T 4 6 10) (.B 9 10 (.T 4 9 10) (.B 6 11 (.T 4 6 11) (.B 9 11 (.T 4 9 11) (.H 1045440909222)))))) (.G 4 0xb421))))) (.G
 4 0xa421))))) (.B 0 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 0 10 (.B 6 9 (.T 4 6 9) (.B 6 10 (.T 4 6 10) (.B 9 10 (.T 0 9 10) (.G 5 0xa9632)))) (.B 5 6 (.T 1 5 6) (.B 5
 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421)))) (.B 5 6 (.T 1 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9)
 (.G 5 0x96530)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B
 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7)
 (.G 4 0x7430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case211 : Valid 0x2004802c06000102840d2006 0x1003401200f03a8168128078 := ⟨tree211, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree212 : Tree 13 :=
 (.B 4 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530)
 (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.G 4 0x7421))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case212 : Valid 0x4802c06000100840d2006 0x3003401200f03a8368128078 := ⟨tree212, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree213 : Tree 13 :=
 (.B 3 6 (.T 1 3 6) (.G 4 0x6432))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case213 : Valid 0x802c02000100840d2006 0x5001204f01a8168028038 := ⟨tree213, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree214 : Tree 13 :=
 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B
 2 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 1 12 (.P
 0xba9876c543210 0x6cba987543210) (.B 2 12 (.S 2 6 0xc87650) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421))))
 (.G 4 0x9421)))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1
 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 3 9 (.B 0 9 (.B 1 10
 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 3 10 (.S 3 6 0xa98761) (.B 0 10 (.P 0xcb8765a942301
 0xcb65a98742301) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 3 11 (.S 3 6 0xb98761) (.B
 0 11 (.P 0xca8765b942301 0xc6b5a98742301) (.B 5 10 (.T 4 5 10) (.B 5 11 (.T 4 5 11) (.B 10 11 (.T 4 10 11) (.G 5 0xba530)))))) (.G
 4 0xb421)))))) (.G 4 0xa421)))) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B
 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 3 6 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 6 0x987650)))))))))))) (.B 0 9 (.B
 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0
 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 0 11 (.S 0 5 0xba921) (.B 5 9 (.T 4 5 9) (.B 5 10 (.T 4 5 10) (.B 9 10 (.T 0 9 10) (.B 5 11 (.T 4 5 11) (.B 9 11 (.T 4 9 11)
 (.H 1464781363686)))))))) (.G 4 0xb421)))) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B
 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 5 9 (.T 4 5 9) (.B 5 10 (.T 4 5 10) (.B 9 10 (.T 4 9 10) (.B 5 11 (.T 4 5 11) (.B 9
 11 (.T 4 9 11) (.H 1464169143672))))))) (.G 4 0xb421)))))) (.G 4 0xa421)))) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10
 (.S 2 6 0xa87650) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 5 9 (.T
 4 5 9) (.B 5 10 (.T 4 5 10) (.B 9 10 (.T 4 9 10) (.G 5 0xa9530)))))) (.G 4 0xa421)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G
 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P
 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba98c76543210
 0x8cba976543210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))))
 (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))
 (.G 4 0x7421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case214 : Valid 0x7002c0600210184052006 0x801200f01a80680a8038 := ⟨tree214, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree215 : Tree 13 :=
 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B
 2 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 1 12 (.P
 0xba9876c543210 0x6cba987543210) (.B 2 12 (.S 2 6 0xc87650) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421))))
 (.G 4 0x9421)))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1
 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 3 9 (.B 0 9 (.B 1 10
 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 3 10 (.B 0 10 (.P 0xcb8765a942301 0xcb65a98742301) (.B
 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 10 (.T 4 5 10)
 (.B 6 10 (.T 4 6 10) (.B 7 10 (.T 3 7 10) (.B 8 10 (.T 3 8 10) (.G 6 0xa87650)))))))))))) (.B 0 10 (.P 0xcb8765a942301 0xcb65a98742301)
 (.B 5 6 (.T 2 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421)))) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T
 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.B 7 9
 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 6 0x987650)))))))))))) (.B 0 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa87650)
 (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb87650)
 (.B 4 11 (.B 3 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 0 11 (.S 0 5 0xba921) (.B 5 6 (.T 2 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11
 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 2 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530))))))
 (.G 4 0xa421)))) (.B 5 6 (.T 2 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96530)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8)
 (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1
 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba98c76543210
 0x8cba976543210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))))
 (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))
 (.G 4 0x7421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case215 : Valid 0x5002c0600010184052006 0x2801200f03a80680a8038 := ⟨tree215, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree216 : Tree 13 :=
 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.T
 0 2 7) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 0 8 (.T 0 2 8) (.B 6
 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.G 5 0x87640)))))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 4 10 (.B 8 9 (.T 4 8 9) (.B 8 10 (.T 4 8 10) (.B 9 10 (.T 4 9 10) (.G 5 0xa9821)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))))
 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.S 4 7 0xcba9875)
 (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case216 : Valid 0x1002c0200010184052006 0x4801204f01a80680a8038 := ⟨tree216, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree217 : Tree 13 :=
 (.B 4 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.B
 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case217 : Valid 0x2c0200010084052006 0x1801200f01a81680a8038 := ⟨tree217, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree218 : Tree 13 :=
 (.B 3 5 (.T 1 3 5) (.B 0 5 (.T 0 1 5) (.G 4 0x5430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case218 : Valid 0xc0000010084052006 0x2002f00a8068028018 := ⟨tree218, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree219 : Tree 13 :=
 (.T 1 3 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case219 : Valid 0x340200110004052006 0x800f00a80e8028018 := ⟨tree219, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree220 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case220 : Valid 0x260200010004052026 0x1800f01a80e8028018 := ⟨tree220, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree221 : Tree 13 :=
 (.B 2 6 (.P 0xcba9875643210 0xcba9875643210) (.B 4 6 (.B 3 6 (.T 1 3 6) (.B 0 6 (.T 0 1 6) (.B 1 7 (.S 1 5 0x76530) (.B 2 7 (.B 4
 7 (.B 3 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.B 4 8 (.B 3 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B
 2 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xba9870) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.S 2 6 0xca9870) (.B 4 12
 (.S 4 7 0xcb98765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xcab9875643210 0xcab9875643210)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 3 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.B 4 10 (.P 0xcb9a875643210
 0xcb9a875643210) (.B 3 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.S 2 6 0xba9870) (.B 4 11 (.B 3 11 (.S 3 6 0xba9871) (.B 5 6 (.T 1
 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6532))))) (.G 4 0xb421)))) (.B 0 10 (.T 0 2 10) (.G 4 0xa430)))) (.B 4 10
 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xcab9875643210 0xcab9875643210) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xbac9875643210
 0xacb9875643210) (.B 4 12 (.S 4 7 0xcba8765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 0 9 (.T 0 2 9) (.G 4 0x9430))))
 (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb9a875643210 0xcb9a875643210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 0 8 (.T 0 2 8) (.B 5 6 (.T 1
 5 6) (.B 5 8 (.T 4 5 8) (.B 6 8 (.T 4 6 8) (.G 5 0x86530)))))) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.B 4
 9 (.P 0xcba8975643210 0xcba8975643210) (.B 3 9 (.B 0 9 (.T 0 2 9) (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.B 4 10 (.P 0xcb98a75643210
 0xcb8a975643210) (.B 0 10 (.T 0 2 10) (.B 8 9 (.T 2 8 9) (.B 8 10 (.T 2 8 10) (.B 9 10 (.T 2 9 10) (.G 5 0xa9840)))))) (.B 4 10 (.B
 3 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xcab9875643210 0xcab9875643210) (.B 4 11 (.B 3 11 (.S 3 6 0xba9871) (.B 5 6 (.T 1 5
 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6532))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10
 (.T 4 6 10) (.G 5 0xa6532))))) (.G 4 0xa421))))) (.B 0 9 (.T 0 2 9) (.G 4 0x9430)))) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P
 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 1
 12 (.S 1 5 0xc6530) (.B 2 12 (.P 0xba9c876543210 0x9cba876543210) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G
 4 0xa421)))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8975643210 0xcba8975643210)
 (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a75643210 0xcb8a975643210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca98b75643210
 0xc8ba975643210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 0 7 (.T 0 2
 7) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 4 6 7) (.G 5 0x76530)))))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.S 1 5 0x86530)
 (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.B 4 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 0 9 (.T 0 2 9) (.B 7 8 (.T 2 7 8) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.G 5 0x98740)))))) (.B 4 9 (.B 3 9
 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P
 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 3 11 (.S 3 6 0xba9871) (.B 5 6 (.T 1 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11)
 (.G 5 0xb6532))))) (.G 4 0xb421)))) (.B 5 6 (.T 1 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6532))))) (.G 4 0xa421))))
 (.B 5 6 (.T 1 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96532))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430))))
 (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8975643210 0xcba8975643210) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb98a75643210
 0xcb8a975643210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca98b75643210 0xc8ba975643210) (.B 4 11 (.B 1 12 (.S 1 5 0xc6530)
 (.B 2 12 (.P 0xba98c75643210 0x8cba975643210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.S 1 5 0x86530) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 4 8 (.B 1 9 (.S 1 5 0x96530) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.S 1 5 0xa6530) (.B 2 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 4 10 (.B 1 11 (.S 1 5 0xb6530) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G
 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))) (.B 3 6 (.T 1 3 6) (.G 4 0x6432))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case221 : Valid 0x802402000100040d2006 0x1a00f01a80e8028038 := ⟨tree221, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree222 : Tree 13 :=
 (.T 0 2 6)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case222 : Valid 0x740240600210104052046 0x801a00f01a80e80a8038 := ⟨tree222, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree223 : Tree 13 :=
 (.P 0xcba9867543210 0xcba9867543210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case223 : Valid 0x100700240600210104152006 0xc01a00f01a80e80a8078 := ⟨tree223, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree224 : Tree 13 :=
 (.B 3 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.B 1 10
 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa98760) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S
 2 6 0xb98760) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.S 2 6 0xc98760) (.B 4 12 (.S 4 7 0xcba8765) (.G 4
 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.B 4 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa98760) (.B 4 10 (.B 3 10 (.S 3 6 0xa98761)
 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb98760) (.B 4 11 (.B 3 11 (.S 3 6 0xb98761) (.B 5 10 (.T 4 5 10)
 (.B 5 11 (.T 4 5 11) (.B 10 11 (.T 4 10 11) (.G 5 0xba532))))) (.G 4 0xb421))))) (.G 4 0xa421)))) (.B 0 9 (.T 0 2 9) (.G 4 0x9430))))
 (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P
 0xba9c876543210 0x9cba876543210) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421))))
 (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa98760) (.B 4 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.S 2 6 0xb98760) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.S 2 6 0xc98760) (.B
 4 12 (.S 4 7 0xcba8765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1
 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.B 0 9 (.T 0 2 9) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6
 0xa98760) (.B 4 10 (.B 3 10 (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301) (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 2 6 7)
 (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 6 9 (.T 2 6 9) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T
 3 6 10) (.B 8 10 (.T 3 8 10) (.H 206071817748))))))))))))) (.B 0 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.S 2
 6 0xb98760) (.B 4 11 (.B 3 11 (.P 0xcab9876543210 0xcab9876543210) (.B 0 11 (.P 0xc98765ba42301 0xc65ba98742301) (.B 5 6 (.T 4 5
 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 6 9 (.T 2 6 9) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T
 2 8 9) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.H 206094420014))))))))))))) (.G 4 0xb421)))) (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4
 5 7) (.B 6 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 6 9 (.T 2 6 9) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.B 5 10 (.T
 4 5 10) (.B 6 10 (.T 4 6 10) (.H 206094419996))))))))))))) (.G 4 0xa421))))) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba9c876543210 0x9cba876543210) (.B 4 12 (.S
 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B
 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case224 : Valid 0xa00700240e00210304052006 0x1000c01a00f01a80e81a8078 := ⟨tree224, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree225 : Tree 13 :=
 (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B
 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9
 (.T 0 2 9) (.B 7 8 (.T 2 7 8) (.B 7 9 (.T 2 7 9) (.B 8 9 (.T 2 8 9) (.G 5 0x98740)))))) (.B 4 9 (.B 3 9 (.B 0 9 (.P 0xcba8765942301
 0xcba5987642301) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.S
 3 6 0xa98761) (.B 0 10 (.P 0xcb87596a42301 0xcb57a96842301) (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 4 11 (.B 3 11 (.S 3 6 0xb98761) (.B 0 11 (.P 0xca87596b42301 0xc5b7a96842301) (.B 5 6 (.T 4 5 6) (.B 5 7 (.B
 6 7 (.T 2 6 7) (.B 5 8 (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 3 6 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T
 3 8 9) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.B 7 10 (.B 9 10 (.T 4 9 10) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.B 7 11
 (.S 7 5 0xba532) (.H 205053340866))))) (.B 8 10 (.P 0xcba9786543210 0xcba9786543210) (.H 207906587934))))))))))) (.B 6 8 (.T 2 6
 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 3 6 9) (.B 8 9 (.T 3 8 9) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.B 7 10
 (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.B 7 11 (.S 7 5 0xba532) (.H 205051450974)))) (.H 205017438750))))))))))) (.B 6 7 (.T
 2 6 7) (.B 5 8 (.P 0xcba9786543210 0xcba9786543210) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 3 6 9) (.B
 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 6 0x987650))))))))))))) (.G 4 0xb421)))))) (.G 4 0xa421))))) (.B 0 9 (.B 1 10 (.P 0xcb9876a543210
 0xcb6a987543210) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.P 0xcb875a6942301 0xcb75a96842301) (.B 5 9 (.T
 4 5 9) (.B 5 10 (.T 4 5 10) (.B 9 10 (.T 4 9 10) (.G 5 0xa9532))))) (.G 4 0xa421)))) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 5 9 (.T 4 5 9) (.B 5 10 (.T 4 5 10) (.B 9 10 (.T 4 9 10) (.G 5 0xa9530)))))) (.G 4 0xa421)))))) (.G 4 0x9421)))))
 (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210
 0xc6ba987543210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P
 0xba98c76543210 0x8cba976543210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421))))
 (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case225 : Valid 0x200700240600210304052006 0x9000c01a08f01a80e81a8078 := ⟨tree225, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree226 : Tree 13 :=
 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case226 : Valid 0x700240600210104052006 0x3000c01a00f01a82e81a8078 := ⟨tree226, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree227 : Tree 13 :=
 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 4 7 (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B
 0 7 (.T 0 2 7) (.B 5 6 (.T 4 5 6) (.B 5 7 (.T 4 5 7) (.B 6 7 (.T 2 6 7) (.G 5 0x76530)))))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P
 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.B 4 9 (.P 0xcba8796543210 0xcba7986543210) (.B 0 9 (.T 0 2 9) (.B 7 8 (.T 2 7 8) (.B 7 9 (.T 2 7 9) (.B
 8 9 (.T 2 8 9) (.G 5 0x98740)))))) (.B 4 9 (.B 3 9 (.B 0 9 (.P 0xcba8765942301 0xcba5987642301) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301) (.B 6 7 (.T 2 6 7)
 (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 6 9 (.T 4 6 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.B 6 10 (.T 4 6 10) (.B 7 10 (.T
 3 7 10) (.B 8 10 (.T 3 8 10) (.B 9 10 (.T 3 9 10) (.G 6 0xa98760)))))))))))) (.B 0 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210)
 (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.B 3 11 (.P 0xc8765b9a42301 0xc756ba9842301) (.B 0 11 (.P 0xc98765ba42301
 0xc65ba98742301) (.B 5 6 (.T 4 5 6) (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.G 5 0xb6530)))))) (.G 4 0xb421)))) (.B 5 6 (.T 4
 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421))))) (.B 0 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb8765a942301
 0xcb65a98742301) (.B 5 6 (.T 4 5 6) (.B 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.G 5 0xa6530)))))) (.G 4 0xa421)))) (.B 5 6 (.T 4
 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96530)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B
 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 4 12 (.S
 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7) (.G 4 0x7430))))
 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case227 : Valid 0x500240600010104052006 0x2801a00f03a80e80a8038 := ⟨tree227, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree228 : Tree 13 :=
 (.B 3 6 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B
 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 0 8
 (.T 0 2 8) (.B 6 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.G 5 0x87640)))))) (.B 4 8 (.B 3 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 3 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2
 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 3 10 (.S 3 6 0xa98761) (.B 5 8 (.T 4 5 8) (.B 5 9 (.T 4 5 9) (.B 8 9 (.T 3 8
 9) (.B 5 10 (.T 4 5 10) (.B 8 10 (.T 4 8 10) (.H 1045406791986))))))) (.G 4 0xa421)))) (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210)
 (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 5 8 (.T 4 5 8) (.B 5 9 (.T 4 5 9) (.B 8 9 (.T 4 8 9) (.B 5 10 (.T 4 5
 10) (.B 8 10 (.T 4 8 10) (.H 1044794571972)))))) (.G 4 0xa421))))) (.G 4 0x9421)))) (.B 0 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 3 9 (.P 0xcba7659842301 0xcba6598742301) (.B 5 8 (.T 4 5 8) (.B 5 9 (.T
 4 5 9) (.B 8 9 (.T 4 8 9) (.G 5 0x98532))))) (.G 4 0x9421)))) (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 4 9 (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8976543210 0xcba8976543210) (.B 5 8 (.T 4
 5 8) (.B 5 9 (.T 4 5 9) (.B 8 9 (.T 4 8 9) (.G 5 0x98530)))))) (.G 4 0x9421)))))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7) (.G 4 0x7430))))
 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.B 1 12 (.P 0xba9876c543210 0x6cba987543210) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.S 4 7 0xcba9875)
 (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421))))) (.B 0 6 (.T 0 2 6) (.G 4 0x6430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case228 : Valid 0x100240200010104052006 0x4801a04f01a80e80a8038 := ⟨tree228, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree229 : Tree 13 :=
 (.B 4 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.P 0xcba9768543210
 0xcba9687543210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.B 1 9 (.P 0xcba8769543210 0xcba6987543210) (.B 2 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.B
 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case229 : Valid 0x240200010004052006 0x1801a00f01a81e80a8038 := ⟨tree229, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree230 : Tree 13 :=
 (.B 3 5 (.T 1 3 5) (.G 4 0x5432))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case230 : Valid 0x40000010004052006 0x2802f00a80e8028018 := ⟨tree230, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree231 : Tree 13 :=
 (.T 0 2 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case231 : Valid 0x3a0200110084012026 0x400f00a8068068018 := ⟨tree231, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree232 : Tree 13 :=
 (.P 0xcba9875643210 0xcba9875643210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case232 : Valid 0x80380200110084092006 0x600f00a8068068038 := ⟨tree232, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree233 : Tree 13 :=
 (.B 3 6 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210)
 (.B 2 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210)
 (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 1 12 (.P
 0xba98765c43210 0x5cba987643210) (.B 2 12 (.S 2 6 0xc87650) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421))))
 (.G 4 0x9421)))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1
 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 3 9 (.S 3 6 0x987651)
 (.B 0 9 (.P 0xcba8765942301 0xcba5987642301) (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B
 3 10 (.S 3 6 0xa87651) (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301) (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.S 2
 6 0xb87650) (.B 4 11 (.B 0 11 (.P 0xca98765b42301 0xc5ba987642301) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5
 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.B 7 9 (.B 8 9 (.B 5 10 (.T 4 5 10) (.B
 6 10 (.T 4 6 10) (.B 7 10 (.B 8 10 (.B 5 11 (.T 4 5 11) (.B 6 11 (.T 4 6 11) (.B 7 11 (.S 7 5 0xba932) (.B 8 11 (.S 8 5 0xba932)
 (.G 6 0xb87650))))) (.B 9 10 (.T 4 9 10) (.H 2300151916704))) (.B 8 10 (.P 0xcba9786543210 0xcba9786543210) (.G 6 0xa87650))))) (.B
 5 10 (.T 4 5 10) (.B 6 10 (.T 4 6 10) (.B 7 10 (.B 8 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 4 9 10) (.G 6 0xa98650)))
 (.H 206169982280))))) (.B 8 9 (.P 0xcba9786543210 0xcba9786543210) (.G 6 0x987650)))))))))))) (.G 4 0xb421)))))) (.G 4 0xa421))))))
 (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8976543210
 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B
 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210)
 (.B 2 12 (.P 0xba98c76543210 0x8cba976543210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421))))) (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210
 0xc5ba987643210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421))))) (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.B 4 7 (.B
 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B
 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2
 11 (.S 2 6 0xb87650) (.B 4 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.S 2 6 0xc87650) (.B 4 12 (.S 4 7 0xcba9765)
 (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9
 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9765843210 0xcba9587643210)
 (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B
 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 3 9 (.B 0 9 (.P 0xcba8765942301 0xcba5987642301) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7
 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.B 5 9 (.T 3 5 9) (.B 6 9 (.T 4 6 9) (.B 7 9 (.T 3 7 9) (.B
 8 9 (.T 3 8 9) (.G 6 0x987650)))))))))))) (.B 0 9 (.P 0xcba8765942301 0xcba5987642301) (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210)
 (.B 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 3 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301) (.B
 6 9 (.T 4 6 9) (.B 6 10 (.T 4 6 10) (.B 9 10 (.T 4 9 10) (.G 5 0xa9630)))))) (.G 4 0xa421)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2
 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B
 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.P 0xba98c76543210
 0x8cba976543210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))))
 (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210
 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))
 (.G 4 0x7421))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case233 : Valid 0x500380600110184012006 0x800600f00a80680e8038 := ⟨tree233, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree234 : Tree 13 :=
 (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.T
 0 2 7) (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 0 8 (.T 0 2 8) (.B 6
 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.G 5 0x87640)))))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2
 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 4 10 (.B 8 9 (.T 4 8 9) (.B 8 10 (.T 4 8 10) (.B 9 10 (.T 4 9 10) (.G 5 0xa9821)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))))
 (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210
 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P
 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 4 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.S 4 7 0xcba9875)
 (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case234 : Valid 0x100380200110184012006 0x4800604f00a80680e8038 := ⟨tree234, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree235 : Tree 13 :=
 (.B 4 6 (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.P 0xcba9765843210
 0xcba9587643210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.B
 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case235 : Valid 0x380200110084012006 0x1800600f00a81680e8038 := ⟨tree235, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree236 : Tree 13 :=
 (.B 0 5 (.T 0 2 5) (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.B 4 6 (.B 3 6 (.P 0xcba9875643210 0xcba9875643210) (.B
 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8
 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B
 2 10 (.S 2 6 0xa87650) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.S 2 6 0xb87650) (.B 4 11 (.B 1 12 (.P 0xba98765c43210
 0x5cba987643210) (.B 2 12 (.S 2 6 0xc87650) (.B 4 12 (.S 4 7 0xcba9765) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4
 0x9421)))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P
 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.B 3 7 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.B 4 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 3 8 (.B 0 8 (.T 0 2 8) (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.S 2 6 0x987650) (.B 4 9 (.B 3 9 (.B 0 9 (.P 0xcba8765942301
 0xcba5987642301) (.B 5 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.B 5 8 (.T 2 5 8) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8)
 (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.B 7 9 (.T 3 7 9) (.B 8 9 (.T 3 8 9) (.G 6 0x987650)))))))))))) (.B 0 9 (.P 0xcba8765942301
 0xcba5987642301) (.B 5 6 (.T 2 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96530)))))) (.G 4 0x9421))))) (.B 0 8 (.T 0 2 8)
 (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8975643210 0xcba8975643210) (.B 4 9 (.B 1
 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a75643210 0xcb8a975643210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210)
 (.B 2 11 (.P 0xca98b75643210 0xc8ba975643210) (.B 4 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210) (.B 2 12 (.P 0xba98c75643210
 0x8cba975643210) (.B 4 12 (.S 4 7 0xcba9865) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))))
 (.B 0 7 (.T 0 2 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210
 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P
 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))
 (.G 4 0x7421)))))) (.B 0 6 (.T 0 2 6) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210)
 (.B 0 7 (.T 0 2 7) (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 0 8 (.T
 0 2 8) (.B 6 7 (.T 2 6 7) (.B 6 8 (.T 2 6 8) (.B 7 8 (.T 2 7 8) (.G 5 0x87640)))))) (.B 4 8 (.B 3 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 3 9 (.P 0xcba7659842301 0xcba6598742301) (.B 0 9 (.P 0xcba8765942301 0xcba5987642301)
 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 3 10 (.P 0xcb9765a842301
 0xcb6a598742301) (.B 0 10 (.P 0xcb98765a42301 0xcb5a987642301) (.B 5 9 (.T 4 5 9) (.B 5 10 (.T 4 5 10) (.B 9 10 (.T 4 9 10) (.G 5
 0xa9530)))))) (.G 4 0xa421)))))) (.G 4 0x9421)))) (.B 0 8 (.P 0xcba9765842301 0xcba9587642301) (.B 1 9 (.P 0xcba8765943210 0xcba5987643210)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 3 9 (.P 0xcba8976543210 0xcba8976543210) (.B 0 9 (.P 0xcba8765942301 0xcba5987642301)
 (.B 5 8 (.T 4 5 8) (.B 5 9 (.T 4 5 9) (.B 8 9 (.T 4 8 9) (.G 5 0x98530)))))) (.G 4 0x9421)))))) (.G 4 0x8421)))))) (.B 4 7 (.B 1
 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210)
 (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210)
 (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.B 1 12 (.P 0xba98765c43210
 0x5cba987643210) (.B 2 12 (.P 0xba987c6543210 0x7cba986543210) (.B 4 12 (.S 4 7 0xcba9875) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G
 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))) (.B 4 6 (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P
 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210
 0xcb5a987643210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P
 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))
 (.G 4 0x7421)))) (.G 4 0x6421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case236 : Valid 0x280200010084012006 0x1400f01a8068068018 := ⟨tree236, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree237 : Tree 13 :=
 (.B 0 5 (.T 0 2 5) (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.B 4 6 (.P 0xcba9875643210 0xcba9875643210) (.B 0 6 (.T
 0 2 6) (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.B 4 7 (.P 0xcba9865743210 0xcba9857643210) (.B 0 7 (.T 0 2 7) (.B 5
 6 (.T 2 5 6) (.B 5 7 (.T 2 5 7) (.B 6 7 (.T 2 6 7) (.G 5 0x76540)))))) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2
 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 4 9 (.B 7 8 (.T 4 7 8) (.B 7 9 (.T 4 7 9) (.B 8 9 (.T 4 8 9) (.G 5 0x98721)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421))))))
 (.B 4 6 (.B 1 7 (.P 0xcba9865743210 0xcba9857643210) (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.P 0xcba9765843210
 0xcba9587643210) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 4 9 (.B 1 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.B
 1 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 2 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.B 1 12 (.P 0xba98765c43210 0x5cba987643210)
 (.B 2 12 (.P 0xba9876c543210 0x6cba987543210) (.B 4 12 (.S 4 7 0xcba9876) (.G 4 0xc421)))) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case237 : Valid 0x80000010084012006 0x2402f00a8068068018 := ⟨tree237, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree238 : Tree 13 :=
 (.B 4 5 (.B 1 6 (.P 0xcba9875643210 0xcba9875643210) (.B 2 6 (.P 0xcba9875643210 0xcba9875643210) (.B 4 6 (.B 1 7 (.P 0xcba9865743210
 0xcba9857643210) (.B 2 7 (.P 0xcba9865743210 0xcba9857643210) (.B 4 7 (.B 1 8 (.P 0xcba9765843210 0xcba9587643210) (.B 2 8 (.P 0xcba9765843210
 0xcba9587643210) (.B 4 8 (.B 1 9 (.P 0xcba8765943210 0xcba5987643210) (.B 2 9 (.P 0xcba8765943210 0xcba5987643210) (.B 4 9 (.B 1
 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 2 10 (.P 0xcb98765a43210 0xcb5a987643210) (.B 4 10 (.B 1 11 (.P 0xca98765b43210 0xc5ba987643210)
 (.B 2 11 (.P 0xca98765b43210 0xc5ba987643210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))) (.G 4 0x5421))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case238 : Valid 0x10004012006 0xc00f00a80e8068018 := ⟨tree238, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree239 : Tree 13 :=
 (.P 0xcba9876534210 0xcba9876534210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case239 : Valid 0x20000004022006 0x10018008018018 := ⟨tree239, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree240 : Tree 13 :=
 (.P 0xcba9876543120 0xcba9876543120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case240 : Valid 0x20024002006 0x30018008038018 := ⟨tree240, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree241 : Tree 13 :=
 (.P 0xcba9876534120 0xcba9876534120)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case241 : Valid 0x40000044002006 0x30038028038018 := ⟨tree241, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree242 : Tree 13 :=
 (.B 1 6 (.B 1 7 (.B 1 8 (.B 1 9 (.S 1 6 0x987650) (.B 2 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11
 (.B 1 12 (.S 1 6 0xc87650) (.B 2 12 (.S 2 6 0xcba950) (.B 4 12 (.B 3 12 (.T 3 4 12) (.G 4 0xc321)) (.G 4 0xc421)))) (.B 4 11 (.B
 3 11 (.T 3 4 11) (.G 4 0xb321)) (.G 4 0xb421)))) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T
 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 2 8 (.B 1 9 (.P 0xcba8976543210 0xcba8976543210) (.B 2 9 (.B 1 10 (.P 0xcb98a76543210
 0xcb8a976543210) (.B 2 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.S 2 6 0xba9850) (.B 4 11 (.B 3 11 (.T 3 4 11)
 (.G 4 0xb321)) (.G 4 0xb421)))) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321))
 (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421)))) (.B 2 7 (.B 1 8 (.P 0xcba9786543210 0xcba9786543210)
 (.B 2 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.S 2 6 0xa98750)
 (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8
 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421)))) (.B 4 7 (.B 3 7 (.T 3 4 7) (.G 4 0x7321)) (.G 4 0x7421)))) (.B 2 6 (.P 0xcba9876543120
 0xcba9876543120) (.B 4 6 (.B 3 6 (.T 3 4 6) (.G 4 0x6321)) (.G 4 0x6421))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case242 : Valid 0xc0080080084042006 0x70038068038018 := ⟨tree242, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree243 : Tree 13 :=
 (.T 3 4 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case243 : Valid 0x340280180004042006 0x800700380e8038018 := ⟨tree243, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree244 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case244 : Valid 0x260280080004042026 0x1800701380e8038018 := ⟨tree244, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree245 : Tree 13 :=
 (.P 0xcba9875634210 0xcba9875634210)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case245 : Valid 0x1802402800801040c2006 0x1a00701380e8038038 := ⟨tree245, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree246 : Tree 13 :=
 (.B 3 6 (.T 3 4 6) (.B 0 6 (.T 0 1 6) (.B 1 7 (.B 2 7 (.P 0xcba9865734210 0xcba9857634210) (.B 4 7 (.B 3 7 (.T 3 4 7) (.B 0 7 (.T
 0 1 7) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 1 5 7) (.B 6 7 (.T 1 6 7) (.G 5 0x76530)))))) (.B 3 7 (.B 0 7 (.T 0 1 7) (.B 1 8 (.B 2 8 (.P
 0xcba9765834210 0xcba9587634210) (.B 4 8 (.P 0xcba9786543210 0xcba9786543210) (.B 3 8 (.B 0 8 (.T 0 1 8) (.B 1 9 (.S 1 6 0x987650)
 (.B 2 9 (.B 4 9 (.B 3 9 (.T 3 4 9) (.B 0 9 (.T 0 2 9) (.B 5 6 (.T 1 5 6) (.B 5 9 (.T 4 5 9) (.B 6 9 (.T 4 6 9) (.G 5 0x96530))))))
 (.B 3 9 (.P 0xcba9568734210 0xcba9657834210) (.B 0 9 (.T 0 2 9) (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.B 4 10 (.P 0xcb9a786543210
 0xcb9a786543210) (.B 3 10 (.P 0xcb9a568734210 0xcb9a657834210) (.B 0 10 (.T 0 2 10) (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.B 4 11
 (.P 0xca9b786543210 0xc9ba786543210) (.B 3 11 (.P 0xca9b568734210 0xc9ba657834210) (.B 0 11 (.T 0 2 11) (.B 1 12 (.S 1 6 0xc87650)
 (.B 2 12 (.B 4 12 (.P 0xba9c786543210 0x9cba786543210) (.B 3 12 (.P 0xba9c568734210 0x9cba657834210) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T
 1 5 7) (.B 6 7 (.T 1 6 7) (.B 5 8 (.T 1 5 8) (.B 6 8 (.T 1 6 8) (.B 7 8 (.T 1 7 8) (.B 5 9 (.B 6 9 (.B 7 9 (.B 8 9 (.B 5 10 (.B 6
 10 (.B 5 11 (.S 5 5 0xba941) (.B 6 11 (.S 6 5 0xba941) (.G 5 0xb6530))) (.B 7 10 (.B 8 10 (.P 0xcba9568734210 0xcba9657834210) (.H
 205627977798)) (.H 205629762390))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530))) (.B 5 10 (.B 6 10 (.B 7 10 (.B
 8 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 9 10 (.T 2 9 10) (.G 5 0xa9840))) (.H 206165999027)) (.B 5 11 (.S 5 5 0xba941) (.H
 204869557435))) (.B 6 10 (.P 0xcba9875643210 0xcba9875643210) (.G 5 0xa6530)))) (.B 8 9 (.P 0xcba9786543210 0xcba9786543210) (.G
 5 0x98740))) (.B 7 9 (.B 8 9 (.P 0xcba9568734210 0xcba9657834210) (.H 205593965574)) (.H 205595750166))) (.B 6 9 (.P 0xcba9875643210
 0xcba9875643210) (.G 5 0x96530))))))))))) (.B 4 12 (.B 3 12 (.T 3 4 12) (.G 4 0xc321)) (.G 4 0xc421))))))) (.B 4 11 (.B 3 11 (.T
 3 4 11) (.G 4 0xb321)) (.G 4 0xb421))))))) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421))))))) (.B 4 9 (.B 3 9 (.T 3
 4 9) (.G 4 0x9321)) (.G 4 0x9421))))) (.B 0 8 (.T 0 1 8) (.B 5 6 (.T 1 5 6) (.B 5 8 (.T 1 5 8) (.B 6 8 (.T 1 6 8) (.G 5 0x86530))))))))
 (.B 2 8 (.B 1 9 (.P 0xcba8976543210 0xcba8976543210) (.B 2 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2 10 (.B 1 11 (.P
 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.B 1 12 (.P 0xba98c76543210 0x8cba976543210) (.B 2 12 (.S 2 6 0xcba980) (.B 4 12 (.B 3
 12 (.T 3 4 12) (.G 4 0xc321)) (.G 4 0xc421)))) (.B 4 11 (.B 3 11 (.T 3 4 11) (.G 4 0xb321)) (.G 4 0xb421)))) (.B 4 10 (.B 3 10 (.T
 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G
 4 0x8321)) (.G 4 0x8421))))) (.B 0 7 (.T 0 1 7) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 1 5 7) (.B 6 7 (.T 1 6 7) (.G 5 0x76530)))))))) (.B
 2 7 (.B 1 8 (.P 0xcba9786543210 0xcba9786543210) (.B 2 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.B 1 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 2 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.S 2 6 0xba9870) (.B 4 11 (.B 3 11 (.T 3 4 11)
 (.G 4 0xb321)) (.G 4 0xb421)))) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321))
 (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421)))) (.B 4 7 (.B 3 7 (.T 3 4 7) (.G 4 0x7321)) (.G 4 0x7421))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case246 : Valid 0x4802406800800040c2006 0x1001a00701381e8038038 := ⟨tree246, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree247 : Tree 13 :=
 (.B 3 6 (.B 0 6 (.T 0 1 6) (.B 1 7 (.B 4 7 (.P 0xcba9867543210 0xcba9867543210) (.B 3 7 (.P 0xcba9857634210 0xcba9865734210) (.B
 0 7 (.T 0 1 7) (.B 1 8 (.B 4 8 (.P 0xcba9768543210 0xcba9687543210) (.B 0 8 (.T 0 1 8) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 1 5 7) (.B
 6 7 (.T 1 6 7) (.B 5 8 (.T 1 5 8) (.B 6 8 (.T 1 6 8) (.H 206064257496)))))))) (.B 2 8 (.B 1 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 2 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.B 1 12 (.P
 0xba98c76543210 0x8cba976543210) (.B 2 12 (.S 2 6 0xcba980) (.B 4 12 (.B 3 12 (.T 3 4 12) (.G 4 0xc321)) (.G 4 0xc421)))) (.B 4 11
 (.B 3 11 (.T 3 4 11) (.G 4 0xb321)) (.G 4 0xb421)))) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3
 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421))))))) (.B 2 7 (.B 1 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 2 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2
 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.S 2 6 0xba9870) (.B 4 11 (.B 3 11 (.T 3 4 11) (.G 4 0xb321)) (.G 4 0xb421))))
 (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8
 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421)))) (.B 4 7 (.B 3 7 (.T 3 4 7) (.G 4 0x7321)) (.G 4 0x7421))))) (.B 0 6 (.T 0 1 6)
 (.B 1 7 (.B 3 7 (.P 0xcba9867543210 0xcba9867543210) (.B 0 7 (.T 0 1 7) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 1 5 7) (.B 6 7 (.T 1 6 7)
 (.G 5 0x76530)))))) (.B 2 7 (.B 1 8 (.P 0xcba9786543210 0xcba9786543210) (.B 2 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B
 2 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.S 2 6 0xba9870)
 (.B 4 11 (.B 3 11 (.T 3 4 11) (.G 4 0xb321)) (.G 4 0xb421)))) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G 4 0xa321)) (.G 4 0xa421)))) (.B 4
 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421)))) (.B 4 7 (.B 3 7 (.T
 3 4 7) (.G 4 0x7321)) (.G 4 0x7421))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case247 : Valid 0x802402800800040c2006 0x5001a04701381e8038038 := ⟨tree247, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree248 : Tree 13 :=
 (.B 2 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.S 2 6 0xa98760) (.B 4 10 (.B 3 10 (.T 3 4 10) (.G
 4 0xa321)) (.G 4 0xa421)))) (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G 4 0x8321))
 (.G 4 0x8421)))) (.B 4 7 (.B 3 7 (.T 3 4 7) (.G 4 0x7321)) (.G 4 0x7421)))) (.B 4 6 (.B 3 6 (.T 3 4 6) (.G 4 0x6321)) (.G 4 0x6421)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case248 : Valid 0x240280080004042006 0x801a00701380e80b8038 := ⟨tree248, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree249 : Tree 13 :=
 (.B 3 5 (.P 0xcba9876534210 0xcba9876534210) (.B 0 5 (.T 0 1 5) (.B 1 6 (.B 2 6 (.P 0xcba9875634210 0xcba9875634210) (.B 4 6 (.P
 0xcba9875643210 0xcba9875643210) (.B 3 6 (.P 0xcba9875634210 0xcba9875634210) (.B 0 6 (.T 0 1 6) (.B 1 7 (.B 3 7 (.P 0xcba9865734210
 0xcba9857634210) (.B 0 7 (.T 0 1 7) (.B 5 6 (.T 1 5 6) (.B 5 7 (.T 1 5 7) (.B 6 7 (.T 1 6 7) (.G 5 0x76530)))))) (.B 2 7 (.B 1 8
 (.P 0xcba9786534210 0xcba9786534210) (.B 2 8 (.B 1 9 (.P 0xcba8796534210 0xcba7986534210) (.B 2 9 (.P 0xcba6598734120 0xcba7659834120)
 (.B 4 9 (.B 3 9 (.T 3 4 9) (.G 4 0x9321)) (.G 4 0x9421)))) (.B 4 8 (.B 3 8 (.T 3 4 8) (.G 4 0x8321)) (.G 4 0x8421)))) (.B 4 7 (.B
 3 7 (.T 3 4 7) (.G 4 0x7321)) (.G 4 0x7421)))))))) (.B 2 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9857643120
 0xcba9865743120) (.B 4 7 (.B 3 7 (.T 3 4 7) (.G 4 0x7321)) (.G 4 0x7421)))) (.B 4 6 (.B 3 6 (.T 3 4 6) (.G 4 0x6321)) (.G 4 0x6421))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case249 : Valid 0x40080080004042006 0x2802700380e8038018 := ⟨tree249, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree250 : Tree 13 :=
 (.B 2 5 (.P 0xcba9876534120 0xcba9876534120) (.B 4 5 (.B 3 5 (.T 3 4 5) (.G 4 0x5321)) (.G 4 0x5421)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case250 : Valid 0x80080004002006 0x40070038068078018 := ⟨tree250, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree251 : Tree 13 :=
 (.G 4 0x4321)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case251 : Valid 0x4002006 0xf00b8068038018 := ⟨tree251, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree252 : Tree 13 :=
 (.P 0xcba9876542310 0xcba9876542310)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case252 : Valid 0x800000200a 0x4000004 := ⟨tree252, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree253 : Tree 13 :=
 (.P 0xcba9876532410 0xcba9876524310)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case253 : Valid 0x10000000002012 0x800400000c := ⟨tree253, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree254 : Tree 13 :=
 (.P 0xcba9876543201 0xcba9876543201)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case254 : Valid 0x800a002 0x1000800400001c := ⟨tree254, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree255 : Tree 13 :=
 (.P 0xcba9876542301 0xcba9876542301)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case255 : Valid 0x10000012002 0x1000800c00801c := ⟨tree255, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree256 : Tree 13 :=
 (.P 0xcba9876532401 0xcba9876524301)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case256 : Valid 0x20000000022002 0x1001800c01801c := ⟨tree256, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree257 : Tree 13 :=
 (.P 0xcba9876510432 0xcba9876521043)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case257 : Valid 0x40020060002002 0x3001800c03801c := ⟨tree257, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree258 : Tree 13 :=
 (.P 0xcba9876510423 0xcba9876520143)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case258 : Valid 0x800a0020002002 0x7001804c03801c := ⟨tree258, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree259 : Tree 13 :=
 (.T 2 3 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case259 : Valid 0x3c02001200a0042002 0xf009804c03801c := ⟨tree259, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree260 : Tree 13 :=
 (.T 0 1 5)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case260 : Valid 0x2e02000200a0042022 0x1000f019804c03801c := ⟨tree260, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree261 : Tree 13 :=
 (.B 4 6 (.B 3 6 (.T 2 3 6) (.B 0 6 (.T 0 1 6) (.B 1 7 (.B 2 7 (.B 4 7 (.B 3 7 (.T 2 3 7) (.B 0 7 (.T 0 1 7) (.B 1 8 (.B 2 8 (.B 4
 8 (.B 1 9 (.S 1 6 0x987650) (.B 2 9 (.S 2 6 0x987653) (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.S 2 6 0xa87653) (.B 4 10 (.B
 1 11 (.S 1 6 0xb87650) (.B 2 11 (.S 2 6 0xb87653) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421))))
 (.B 3 8 (.T 2 3 8) (.B 0 8 (.T 0 1 8) (.G 4 0x8430)))) (.B 4 8 (.B 1 9 (.S 1 6 0x987650) (.B 2 9 (.B 4 9 (.B 1 10 (.S 1 6 0xa87650)
 (.B 2 10 (.S 2 6 0xa97653) (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.S 2 6 0xb97653) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G
 4 0xa421)))) (.G 4 0x9421)))) (.B 0 8 (.T 0 1 8) (.G 4 0x8420)))) (.B 2 8 (.P 0xcba9876540123 0xcba9876540123) (.B 4 8 (.B 1 9 (.P
 0xcba8976543210 0xcba8976543210) (.B 2 9 (.P 0xcba8976540123 0xcba8976540123) (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 2 10 (.P 0xcb98a76540123 0xcb8a976540123) (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.P 0xca98b76540123
 0xc8ba976540123) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))))) (.B 3 7 (.T 2
 3 7) (.B 0 7 (.T 0 1 7) (.G 4 0x7430)))) (.B 4 7 (.B 1 8 (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.S 1 6 0x987650)
 (.B 2 9 (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.S 2 6 0xba9653) (.B 4 11 (.S 4
 7 0xba98765) (.G 4 0xb421)))) (.B 3 10 (.T 2 3 10) (.G 4 0xa431))) (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xcab9876543210
 0xcab9876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10
 (.S 1 6 0xa87650) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xca9b876543210
 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 0 8 (.T 0 1 8) (.G 4 0x8420))))
 (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8976543210 0xcba8976543210) (.B 2 9 (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2
 10 (.S 2 6 0xa98653) (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.S 2 6 0xb98653) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2
 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.T 2 3 8) (.G 4 0x8431))) (.B 4 8 (.B 1 9
 (.P 0xcba8976543210 0xcba8976543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 0 7 (.T 0 1
 7) (.G 4 0x7420)))) (.B 2 7 (.P 0xcba9876540123 0xcba9876540123) (.B 4 7 (.B 1 8 (.P 0xcba9786543210 0xcba9786543210) (.B 2 8 (.P
 0xcba9786540123 0xcba9786540123) (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.P 0xcba8796540123 0xcba7986540123)
 (.B 4 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.P 0xcb987a6540123 0xcb7a986540123) (.B 4 10 (.B 1 11 (.P 0xca987b6543210
 0xc7ba986543210) (.B 2 11 (.P 0xca987b6540123 0xc7ba986540123) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))) (.B 3 6 (.T 2 3 6) (.B 0 6 (.T 0 1 6) (.G 4 0x6430))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case261 : Valid 0x1802c02000201a00c2002 0x1200f019804c03803c := ⟨tree261, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree262 : Tree 13 :=
 (.B 4 6 (.B 1 7 (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.B 2 8 (.P 0xcba9768543210 0xcba9687543210) (.B 4 8
 (.B 1 9 (.S 1 6 0x987650) (.B 2 9 (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.B 4
 11 (.S 4 7 0xba98765) (.B 3 11 (.T 2 3 11) (.G 4 0xb431))) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.B 3 10 (.T 2 3 10) (.G
 4 0xa431))) (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xcab9876543210 0xcab9876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G
 4 0xa421)))) (.G 4 0x9421)))) (.B 0 8 (.T 0 1 8) (.G 4 0x8420)))) (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8976543210 0xcba8976543210) (.B
 2 9 (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2 10 (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11
 (.S 2 6 0xba9853) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.B 3 10 (.T 2 3 10) (.G 4 0xa431))) (.B 4 10 (.B 1 11 (.P 0xca98b76543210
 0xc8ba976543210) (.B 2 11 (.P 0xcab9876543210 0xcab9876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B
 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.T 2 3 8) (.G 4 0x8431))) (.B 4 8 (.B 1 9 (.P 0xcba8976543210 0xcba8976543210)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 4 10 (.B 1 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 0 7 (.T 0 1 7) (.G 4 0x7420)))) (.B 2 7 (.B 4 7 (.B 1 8 (.P
 0xcba9786543210 0xcba9786543210) (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.B 4 9 (.B 1 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 2 10 (.S 2 6 0xa98753) (.B 4 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.S 2 6 0xb98753) (.B
 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.P 0xcb987a6543210
 0xcb7a986543210) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210) (.B 4 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.P
 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.T 2 3 8)
 (.G 4 0x8431))) (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10
 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.B 3 7 (.T 2 3 7) (.G 4 0x7431))) (.B 4 7 (.B 1 8 (.P 0xcba9786543210 0xcba9786543210) (.B 2 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.P 0xcba8796543210 0xcba7986543210) (.B 4 9 (.B 1
 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210)
 (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G
 4 0x8421)))) (.G 4 0x7421)))) (.B 0 6 (.T 0 1 6) (.G 4 0x6420)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case262 : Valid 0x802c02000200a00c2002 0x1001200f019814c03803c := ⟨tree262, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree263 : Tree 13 :=
 (.B 2 6 (.P 0xcba9876540123 0xcba9876540123) (.B 4 6 (.B 1 7 (.P 0xcba9867543210 0xcba9867543210) (.B 2 7 (.P 0xcba9867540123 0xcba9867540123)
 (.B 4 7 (.B 1 8 (.P 0xcba9768543210 0xcba9687543210) (.B 2 8 (.P 0xcba9768540123 0xcba9687540123) (.B 4 8 (.B 1 9 (.P 0xcba8769543210
 0xcba6987543210) (.B 2 9 (.P 0xcba8769540123 0xcba6987540123) (.B 4 9 (.B 1 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 2 10 (.P
 0xcb9876a540123 0xcb6a987540123) (.B 4 10 (.B 1 11 (.P 0xca9876b543210 0xc6ba987543210) (.B 2 11 (.P 0xca9876b540123 0xc6ba987540123)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case263 : Valid 0x2c02000200a0042002 0x801200f019804c0b803c := ⟨tree263, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree264 : Tree 13 :=
 (.B 3 5 (.T 2 3 5) (.B 0 5 (.T 0 1 5) (.G 4 0x5430)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case264 : Valid 0xc00000200a0042002 0x2002f009804c03801c := ⟨tree264, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree265 : Tree 13 :=
 (.B 4 5 (.B 3 5 (.P 0xcba9876540132 0xcba9876541023) (.B 0 5 (.T 0 1 5) (.B 1 6 (.B 2 6 (.P 0xcba9875643210 0xcba9875643210) (.B
 4 6 (.B 3 6 (.P 0xcba9875642310 0xcba9875642310) (.B 0 6 (.T 0 1 6) (.B 1 7 (.B 2 7 (.P 0xcba9865743210 0xcba9857643210) (.B 4 7
 (.B 3 7 (.P 0xcba9865742310 0xcba9857642310) (.B 0 7 (.T 0 1 7) (.B 1 8 (.B 2 8 (.P 0xcba9765843210 0xcba9587643210) (.B 4 8 (.B
 1 9 (.S 1 6 0x987650) (.B 2 9 (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.B 4 11 (.S
 4 7 0xba98765) (.B 3 11 (.T 2 3 11) (.G 4 0xb431))) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.B 3 10 (.T 2 3 10) (.G 4 0xa431)))
 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xcab9876543210 0xcab9876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G
 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.S 1 6 0xa87650) (.B 2 10 (.P 0xcb9a876543210 0xcb9a876543210)
 (.B 4 10 (.B 1 11 (.S 1 6 0xb87650) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G
 4 0xa421)))) (.G 4 0x9421)))) (.B 0 8 (.T 0 1 8) (.G 4 0x8420)))) (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8976542310 0xcba8976542310) (.B
 2 9 (.B 4 9 (.B 1 10 (.P 0xcb98a76542310 0xcb8a976542310) (.B 2 10 (.B 4 10 (.B 1 11 (.P 0xca98b76542310 0xc8ba976542310) (.B 2 11
 (.P 0xc765ba9840123 0xc8765ba940123) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.B 3 10 (.T 2 3 10) (.G 4 0xa431))) (.B 4 10 (.B
 1 11 (.P 0xca98b76542310 0xc8ba976542310) (.B 2 11 (.P 0xcab9876543210 0xcab9876543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.B 3 9 (.T 2 3 9) (.G 4 0x9431))) (.B 4 9 (.B 1 10 (.P 0xcb98a76542310 0xcb8a976542310) (.B 2 10 (.P 0xcb9a876543210
 0xcb9a876543210) (.B 4 10 (.B 1 11 (.P 0xca98b76542310 0xc8ba976542310) (.B 2 11 (.P 0xca9b876543210 0xc9ba876543210) (.B 4 11 (.S
 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.T 2 3 8) (.G 4 0x8431))) (.B 4 8 (.B 1 9 (.P 0xcba8976542310
 0xcba8976542310) (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb98a76542310 0xcb8a976542310) (.B 2 10 (.P
 0xcb98a76543210 0xcb8a976543210) (.B 4 10 (.B 1 11 (.P 0xca98b76542310 0xc8ba976542310) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210)
 (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))))) (.B 0 7 (.T 0 1 7) (.G 4 0x7420))))
 (.B 2 7 (.B 4 7 (.B 1 8 (.P 0xcba9786543210 0xcba9786543210) (.B 2 8 (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9
 (.P 0xcba6598741023 0xcba7659840132) (.B 4 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.P 0xcb965a8741023 0xcb7a659840132)
 (.B 4 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.P 0xca965b8741023 0xc7ba659840132) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.B 3 8 (.T 2 3 8) (.G 4 0x8431))) (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210)
 (.B 2 9 (.P 0xcba8976543210 0xcba8976543210) (.B 4 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.P 0xcb98a76543210 0xcb8a976543210)
 (.B 4 10 (.B 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.P 0xca98b76543210 0xc8ba976543210) (.B 4 11 (.S 4 7 0xba98765)
 (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.B 3 7 (.T 2 3 7) (.G 4 0x7431))) (.B 4 7 (.B 1 8 (.P 0xcba9786543210
 0xcba9786543210) (.B 2 8 (.P 0xcba9786543210 0xcba9786543210) (.B 4 8 (.B 1 9 (.P 0xcba8796543210 0xcba7986543210) (.B 2 9 (.P 0xcba8796543210
 0xcba7986543210) (.B 4 9 (.B 1 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 2 10 (.P 0xcb987a6543210 0xcb7a986543210) (.B 4 10 (.B
 1 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 2 11 (.P 0xca987b6543210 0xc7ba986543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))))) (.B 0 6 (.T 0 1 6) (.G 4 0x6420)))) (.B 2 6 (.B 4 6 (.B 1 7
 (.P 0xcba9867542310 0xcba9867542310) (.B 2 7 (.P 0xcba9857640123 0xcba9865740123) (.B 4 7 (.B 1 8 (.P 0xcba9768542310 0xcba9687542310)
 (.B 2 8 (.P 0xcba9758640123 0xcba9685740123) (.B 4 8 (.B 1 9 (.P 0xcba8769542310 0xcba6987542310) (.B 2 9 (.P 0xcba8759640123 0xcba6985740123)
 (.B 4 9 (.B 1 10 (.P 0xcb9876a542310 0xcb6a987542310) (.B 2 10 (.P 0xcb9875a640123 0xcb6a985740123) (.B 4 10 (.B 1 11 (.P 0xca9876b542310
 0xc6ba987542310) (.B 2 11 (.P 0xca9875b640123 0xc6ba985740123) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G
 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.B 3 6 (.T 2 3 6) (.G 4 0x6431))) (.B 4 6 (.B 1 7 (.P 0xcba9867542310 0xcba9867542310)
 (.B 2 7 (.P 0xcba9867543210 0xcba9867543210) (.B 4 7 (.B 1 8 (.P 0xcba9768542310 0xcba9687542310) (.B 2 8 (.P 0xcba9768543210 0xcba9687543210)
 (.B 4 8 (.B 1 9 (.P 0xcba8769542310 0xcba6987542310) (.B 2 9 (.P 0xcba8769543210 0xcba6987543210) (.B 4 9 (.B 1 10 (.P 0xcb9876a542310
 0xcb6a987542310) (.B 2 10 (.P 0xcb9876a543210 0xcb6a987543210) (.B 4 10 (.B 1 11 (.P 0xca9876b542310 0xc6ba987542310) (.B 2 11 (.P
 0xca9876b543210 0xc6ba987543210) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421)))) (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421))))
 (.G 4 0x7421)))) (.G 4 0x6421)))))) (.B 0 5 (.T 0 1 5) (.G 4 0x5420)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case265 : Valid 0x40000020020042002 0x800f00980cc03801c := ⟨tree265, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree266 : Tree 13 :=
 (.B 2 5 (.P 0xcba9876540123 0xcba9876540123) (.B 4 5 (.B 1 6 (.P 0xcba9875642310 0xcba9875642310) (.B 2 6 (.P 0xcba9875640123 0xcba9875640123)
 (.B 4 6 (.B 1 7 (.P 0xcba9865742310 0xcba9857642310) (.B 2 7 (.P 0xcba9865740123 0xcba9857640123) (.B 4 7 (.B 1 8 (.P 0xcba9765842310
 0xcba9587642310) (.B 2 8 (.P 0xcba9765840123 0xcba9587640123) (.B 4 8 (.B 1 9 (.P 0xcba8765942310 0xcba5987642310) (.B 2 9 (.P 0xcba8765940123
 0xcba5987640123) (.B 4 9 (.B 1 10 (.P 0xcb98765a42310 0xcb5a987642310) (.B 2 10 (.P 0xcb98765a40123 0xcb5a987640123) (.B 4 10 (.B
 1 11 (.P 0xca98765b42310 0xc5ba987642310) (.B 2 11 (.P 0xca98765b40123 0xc5ba987640123) (.B 4 11 (.S 4 7 0xba98765) (.G 4 0xb421))))
 (.G 4 0xa421)))) (.G 4 0x9421)))) (.G 4 0x8421)))) (.G 4 0x7421)))) (.G 4 0x6421)))) (.G 4 0x5421)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case266 : Valid 0x20020002002 0x400f009804c07801c := ⟨tree266, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree267 : Tree 13 :=
 (.B 2 4 (.P 0xcba9876534210 0xcba9876534210) (.B 3 4 (.P 0xcba9876524310 0xcba9876532410) (.G 4 0x4320)))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case267 : Valid 0x2002 0x3003802c03801c := ⟨tree267, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def tree268 : Tree 13 :=
 (.B 0 2 (.P 0xcba9876543120 0xcba9876543120) (.B 0 3 (.P 0xcba9876542130 0xcba9876541320) (.B 1 2 (.P 0xcba9876543021 0xcba9876543102)
 (.B 1 3 (.P 0xcba9876542031 0xcba9876541302) (.B 2 3 (.P 0xcba9876541032 0xcba9876541032) (.G 4 0x3210))))))
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
lemma case268 : Valid 0x0 0x2002 := ⟨tree268, by decide +kernel⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
lemma allCases : Valid 0 0 :=
 (joinCase 0 1 (joinCase 0 2 (joinCase 0 3 (joinCase 0 4 case1 (joinCase 1 2 case2 (joinCase 1 3 case3 (joinCase 1 4
 (joinCase 2 3 case4 (joinCase 2 4 (joinCase 3 4 case5 (joinCase 1 5 (joinCase 2 5 case6 (joinCase 4 5 case7 (joinCase 3
 5 case8 case9))) case10)) (joinCase 3 4 case11 (joinCase 1 5 (joinCase 2 5 (joinCase 4 5 case12 (joinCase 3 5 case13 (joinCase 0
 5 case14 (joinCase 1 6 case15 case16)))) case17) case18)))) case19)))) (joinCase 0 4 case20 (joinCase 1 2 case21 (joinCase 1 3 (joinCase 1 4
 case22 (joinCase 2 3 case23 (joinCase 2 4 (joinCase 3 4 (joinCase 1 5 (joinCase 2 5 (joinCase 4 5 case24 (joinCase 3 5
 case25 (joinCase 0 5 case26 (joinCase 1 6 (joinCase 2 6 (joinCase 4 6 case27 (joinCase 3 6 case28 (joinCase 0 6 case29 (joinCase
 1 7 case30 (joinCase 2 7 case31 (joinCase 4 7 (joinCase 3 7 case32 (joinCase 0 7 (joinCase 1 8 case33 (joinCase 2 8
 case34 (joinCase 4 8 (joinCase 3 8 case35 (joinCase 0 8 case36 (joinCase 1 9 case37 (joinCase 2 9 case38 (joinCase 4 9 case39
 (joinCase 3 9 case40 case41)))))) (joinCase 3 8 case42 case43)))) (joinCase 1 8 case44 (joinCase 2 8 case45 (joinCase 4 8 case46 case47))))) case48))))))
 (joinCase 4 6 (joinCase 3 6 case49 (joinCase 0 6 case50 (joinCase 1 7 case51 (joinCase 2 7 (joinCase 4 7 case52 (joinCase 3
 7 (joinCase 0 7 case53 (joinCase 1 8 case54 (joinCase 2 8 case55 (joinCase 4 8 (joinCase 3 8 case56 (joinCase 0 8 case57
 case58)) (joinCase 3 8 case59 (joinCase 0 8 case60 case61)))))) (joinCase 0 7 case62 (joinCase 1 8 case63 (joinCase 2 8 case64 (joinCase 4
 8 case65 (joinCase 3 8 (joinCase 0 8 case66 case67) case68))))))) (joinCase 4 7 case69 (joinCase 3 7 (joinCase 0 7 (joinCase 1 8
 case70 (joinCase 2 8 case71 (joinCase 4 8 case72 (joinCase 3 8 (joinCase 0 8 case73 (joinCase 1 9 case74 (joinCase 2 9 case75
 (joinCase 4 9 case76 (joinCase 3 9 case77 (joinCase 0 9 case78 case79)))))) case80)))) (joinCase 1 8 case81 (joinCase 2 8 case82 (joinCase 4
 8 case83 (joinCase 3 8 case84 case85))))) case86)))))) (joinCase 3 6 case87 (joinCase 0 6 case88 (joinCase 1 7 case89 (joinCase 2 7 case90
 (joinCase 4 7 (joinCase 3 7 case91 (joinCase 0 7 (joinCase 1 8 case92 (joinCase 2 8 case93 (joinCase 4 8 case94 (joinCase 3
 8 (joinCase 0 8 case95 (joinCase 1 9 case96 (joinCase 2 9 case97 (joinCase 4 9 case98 (joinCase 3 9 case99 case100))))) case101)))) (joinCase
 1 8 case102 (joinCase 2 8 case103 (joinCase 4 8 case104 (joinCase 3 8 (joinCase 0 8 case105 (joinCase 1 9 case106 (joinCase 2
 9 case107 (joinCase 4 9 case108 (joinCase 3 9 case109 (joinCase 0 9 case110 case111)))))) case112)))))) (joinCase 3 7 (joinCase 0 7 case113 case114)
 case115)))))))) (joinCase 2 6 case116 (joinCase 4 6 (joinCase 3 6 case117 (joinCase 0 6 (joinCase 1 7 case118 (joinCase 2 7 case119 (joinCase
 4 7 case120 (joinCase 3 7 case121 case122)))) (joinCase 1 7 case123 (joinCase 2 7 case124 (joinCase 4 7 (joinCase 3 7 case125 (joinCase
 0 7 case126 (joinCase 1 8 case127 (joinCase 2 8 case128 (joinCase 4 8 case129 (joinCase 3 8 case130 case131)))))) (joinCase 3 7 (joinCase
 0 7 case132 (joinCase 1 8 case133 (joinCase 2 8 case134 (joinCase 4 8 case135 (joinCase 3 8 case136 (joinCase 0 8 (joinCase 1
 9 case137 (joinCase 2 9 case138 (joinCase 4 9 case139 (joinCase 3 9 case140 (joinCase 0 9 case141 case142))))) case143)))))) (joinCase 0 7 case144
 case145))))))) (joinCase 3 6 case146 (joinCase 0 6 case147 case148)))))))) (joinCase 4 5 case149 (joinCase 3 5 case150 (joinCase 0 5 case151 (joinCase 1
 6 (joinCase 2 6 case152 (joinCase 4 6 case153 (joinCase 3 6 case154 (joinCase 0 6 case155 (joinCase 1 7 case156 (joinCase 2 7
 (joinCase 4 7 case157 (joinCase 3 7 case158 (joinCase 0 7 case159 (joinCase 1 8 case160 (joinCase 2 8 case161 (joinCase 4 8 case162
 case163)))))) case164)))))) (joinCase 2 6 (joinCase 4 6 case165 (joinCase 3 6 case166 (joinCase 0 6 case167 (joinCase 1 7 case168 (joinCase 2 7
 case169 (joinCase 4 7 (joinCase 3 7 case170 (joinCase 0 7 case171 (joinCase 1 8 case172 (joinCase 2 8 case173 (joinCase 4 8 case174
 (joinCase 3 8 case175 case176)))))) case177)))))) case178)))))) case179) (joinCase 1 5 (joinCase 2 5 case180 (joinCase 4 5 (joinCase 3 5 case181 (joinCase 0
 5 case182 (joinCase 1 6 (joinCase 2 6 case183 (joinCase 4 6 (joinCase 3 6 case184 (joinCase 0 6 case185 (joinCase 1 7 case186
 (joinCase 2 7 (joinCase 4 7 case187 (joinCase 3 7 (joinCase 0 7 case188 (joinCase 1 8 case189 (joinCase 2 8 case190 case191))) case192))
 case193)))) case194)) (joinCase 2 6 case195 (joinCase 4 6 (joinCase 3 6 case196 case197) case198))))) case199)) (joinCase 2 5 case200 (joinCase 4 5 (joinCase
 3 5 case201 case202) case203)))) (joinCase 3 4 case204 (joinCase 1 5 (joinCase 2 5 (joinCase 4 5 (joinCase 3 5 case205 (joinCase 0
 5 case206 (joinCase 1 6 (joinCase 2 6 case207 (joinCase 4 6 (joinCase 3 6 case208 (joinCase 0 6 case209 (joinCase 1 7 case210
 (joinCase 2 7 case211 case212)))) case213)) (joinCase 2 6 (joinCase 4 6 (joinCase 3 6 case214 case215) case216) case217)))) case218) (joinCase 4 5 (joinCase
 3 5 case219 (joinCase 0 5 case220 (joinCase 1 6 case221 (joinCase 2 6 (joinCase 4 6 (joinCase 3 6 (joinCase 0 6 case222
 (joinCase 1 7 case223 (joinCase 2 7 (joinCase 4 7 case224 case225) case226))) case227) case228) case229)))) case230)) (joinCase 2 5 (joinCase 4 5 (joinCase
 3 5 (joinCase 0 5 case231 (joinCase 1 6 case232 (joinCase 2 6 (joinCase 4 6 case233 case234) case235))) case236) case237) case238)))))) (joinCase 1
 4 case239 (joinCase 2 3 case240 (joinCase 2 4 case241 (joinCase 3 4 (joinCase 1 5 (joinCase 2 5 case242 (joinCase 4 5 (joinCase
 3 5 case243 (joinCase 0 5 case244 (joinCase 1 6 (joinCase 2 6 case245 (joinCase 4 6 case246 case247)) case248))) case249)) case250) case251)))))))) (joinCase
 0 3 case252 (joinCase 0 4 case253 (joinCase 1 2 case254 (joinCase 1 3 case255 (joinCase 1 4 case256 (joinCase 2 3 (joinCase 2
 4 case257 (joinCase 3 4 case258 (joinCase 1 5 (joinCase 2 5 (joinCase 4 5 (joinCase 3 5 case259 (joinCase 0 5 case260 (joinCase
 1 6 (joinCase 2 6 case261 case262) case263))) case264) case265) case266))) case267))))))) case268)

end FiveDoubles

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3
  dsimp only
  intro Q ht _ hi _
  obtain ⟨c,hc⟩ := FiveDoubles.allCases
  obtain ⟨f,h⟩ := FiveDoubles.solution (Q := Q) (hl := by decide) (by decide) ht.1 hi _ c hc
  refine ⟨f,fun i j hij hm => h i j hij ?_⟩
  simp only [FiveDoubles.required, hm, Bool.not_false]
