import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Polymath45
-- H2 := let w (i:Fin 10):Nat:=if i.val<8 then 2 else 1   let b (x:Fin 18):Fin 10:=⟨if x.val<16 then x.val/2 else x.val-8,by split <;> omega⟩   ∀ Q:SimpleGraph (Fin 10),Maximal (fun D:SimpleGraph (Fin 10)=>D.CliqueFree 3) Q→   (∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)→   (∀ A:Finset (Fin 10),Q.IsIndepSet (A:Set (Fin 10))→(∑ i∈A,w i)≤7)→   (∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j))∨   (∃ e:Fin 18≃Fin 18,∀ i j,(Q.comap b).Adj i j↔(e i).val≠(e j).val ∧     (0xc19cc19c04c61318e4ce4db66d80000c08401e:Nat).testBit (max (e i).val (e j).val*(max (e i).val (e j).val-1)/2+min (e i).val (e j).val)=true)

/-!
Eight of the ten vertices have weight two, so any four of these vertices
must span an edge. We maximize a binary adjacency string over all relabelings
that preserve the weights. In the resulting order we explore the edges
between the doubled vertices first. At a leaf we exhibit either a triangle,
four independent doubled vertices, four doubled neighbours of a vertex,
a relabeling giving a larger string, the required embedding, or the
exceptional isomorphism. The tree below checks all of these certificates.
The maximality and distinct-neighbourhood assumptions will not be needed.
-/

namespace DoubledEight
open Finset SimpleGraph
open scoped Classical

abbrev V := Fin 10
abbrev W := Fin 18

def w (i : V) : ℕ := if i.val < 8 then 2 else 1
def b (x : W) : V := ⟨if x.val < 16 then x.val / 2 else x.val - 8, by split <;> omega⟩

def required (i j : V) : Bool :=
  !(618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val)

def exceptional (i j : W) : Prop :=
  i.val ≠ j.val ∧
    (0xc19cc19c04c61318e4ce4db66d80000c08401e : ℕ).testBit
      (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val) = true

instance (i j : W) : Decidable (exceptional i j) := by unfold exceptional; infer_instance

def Goal (Q : SimpleGraph V) (v : V → V) : Prop :=
  (∃ f : V ↪ W, ∀ i j, i < j → required i j = true → ¬Q.Adj (v (b (f i))) (v (b (f j)))) ∨
  (∃ e : W ≃ W, ∀ i j, Q.Adj (v (b i)) (v (b j)) ↔ exceptional (e i) (e j))

lemma raiseLabels {Q : SimpleGraph V} (v : V ↪ V) (hv : ∀ i, w (v i) = w i)
    (g : Goal Q v) : Goal Q id := by
  let h (i : W) := if i.val < 16 then 2 * (v (b i)).val + i.val % 2 else (v (b i)).val + 8
  have good (i : W) : h i < 18 ∧ (if h i < 16 then h i / 2 else h i - 8) = (v (b i)).val ∧
      (i.val < 16 → h i % 2 = i.val % 2) := by
    have e := hv (b i)
    unfold w at e
    have bi : (b i).val = if i.val < 16 then i.val / 2 else i.val - 8 := rfl
    dsimp only [h]
    split_ifs at * <;> omega
  let r (i : W) : W := ⟨h i, (good i).1⟩
  have hr (i : W) : b (r i) = v (b i) := Fin.ext (good i).2.1
  have hinj : Function.Injective r := by
    intro i j hij
    have he := v.injective ((hr i).symm.trans ((congrArg b hij).trans (hr j)))
    have hv' : h i = h j := congrArg Fin.val hij
    have hi := (good i).2.2
    have hj := (good j).2.2
    have hvb := congrArg Fin.val he
    dsimp only [b] at hvb
    apply Fin.ext
    split_ifs at hvb <;> omega
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj)
  have he (i : W) : b (e i) = v (b i) := hr i
  rcases g with ⟨f, hf⟩ | ⟨p, hp⟩
  · left
    refine ⟨f.trans e.toEmbedding, fun i j hij ht => ?_⟩
    change ¬Q.Adj (b (e (f i))) (b (e (f j)))
    rw [he, he]
    exact hf i j hij ht
  · right
    refine ⟨e.symm.trans p, ?_⟩
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simpa only [id_eq, he, Equiv.trans_apply, Equiv.symm_apply_apply] using hp i j

def index (a b : V) : ℕ := 10 * a.val + b.val

def addPair (s : ℕ) (a b : V) := (s ||| 2 ^ index a b) ||| 2 ^ index b a

def supports (s : ℕ) (R : V → V → Prop) : Prop :=
  ∀ i j, s.testBit (index i j) = true → R i j

lemma extend {s : ℕ} {R : V → V → Prop} (h : supports s R) {a b : V}
    (hab : R a b) (hba : R b a) : supports (addPair s a b) R := by
  have key (i j u v : V) (he : index i j = index u v) : i = u ∧ j = v := by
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

abbrev Pair := V × V
noncomputable def score (Q : SimpleGraph V) (v : V → V) : List Pair → ℕ
  | [] => 0
  | (i,j) :: l => (if Q.Adj (v i) (v j) then 2 ^ l.length else 0) + score Q v l

lemma score_lt (Q : SimpleGraph V) (v : V → V) (l : List Pair) :
    score Q v l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons e l ih =>
    rcases e with ⟨i,j⟩
    rw [score, List.length_cons, pow_succ]
    split <;> omega

def improves (s t : ℕ) (p : V → V) : List Pair → Bool
  | [] => false
  | (i,j) :: l =>
    let add := s.testBit (index (p i) (p j))
    let del := t.testBit (index i j)
    (add && del) || ((add || del) && improves s t p l)

lemma improves_sound {Q : SimpleGraph V} {v : V → V} {s t : ℕ}
    (hs : supports s fun i j => Q.Adj (v i) (v j))
    (hn : supports t fun i j => ¬Q.Adj (v i) (v j))
    (p : V → V) (l : List Pair) (h : improves s t p l = true) :
    score Q v l < score Q (v ∘ p) l := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rcases e with ⟨i,j⟩
    simp only [improves, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [score, Function.comp_apply]
    rcases h with ⟨ha,hd⟩ | ⟨ha | hd,hr⟩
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

def order : List Pair := [
  (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),
  (1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),
  (2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),
  (4,7),(5,6),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),
  (4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),
  (4,9),(5,9),(6,9),(7,9),(8,9)]

def Best (Q : SimpleGraph V) (v : V ↪ V) :=
  ∀ f : V ↪ V, (∀ i, w (f i) = w i) → score Q f order ≤ score Q v order

lemma choose (Q : SimpleGraph V) : ∃ v : V ↪ V, (∀ i, w (v i) = w i) ∧ Best Q v := by
  let U := univ.filter (fun v : V ↪ V => ∀ i, w (v i) = w i)
  have hu : U.Nonempty :=
    ⟨Function.Embedding.refl V, mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image U (fun v => score Q v order) hu
  exact ⟨v,(mem_filter.mp hv).2, fun f hf => hm f (mem_filter.mpr ⟨mem_univ _, hf⟩)⟩

lemma inj {n : ℕ} {α : Type} (p : Fin n → α)
    (h : ∀ i j, i < j → p i ≠ p j) : Function.Injective p := by
  intro i j he
  rcases lt_trichotomy i j with hlt | eq | hgt
  · exact ((h i j hlt) he).elim
  · exact eq
  · exact ((h j i hgt) he.symm).elim

lemma four {Q : SimpleGraph V} (hi : ∀ A : Finset V,
    Q.IsIndepSet (A : Set V) → (∑ i ∈ A, w i) ≤ 7)
    (p : Fin 4 ↪ V) (hw : ∀ i, w (p i) = 2)
    (hn : ∀ i j, i ≠ j → ¬Q.Adj (p i) (p j)) : False := by
  have h := hi (univ.map p) (by
    intro x hx y hy hne
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := mem_map.mp hy
    exact hn i j (fun eq => hne (by rw [eq])))
  rw [sum_map] at h
  simp [hw] at h

-- A permutation and its inverse are encoded by the ten decimal digits
-- of two numbers, starting with the units digit.
def digits (m : ℕ) (i : V) : V := ⟨m / 10 ^ i.val % 10, Nat.mod_lt _ (by decide)⟩

def absent (t : ℕ) (i j : V) := i = j ∨ t.testBit (index i j) = true
instance (t : ℕ) (i j : V) : Decidable (absent t i j) := by unfold absent; infer_instance

inductive Tree where
  | branch (a b : V) (yes no : Tree)
  | tri (a b c : V)
  | gap (p : Fin 4 → V)
  | star (a : V) (p : Fin 4 → V)
  | perm (m n : ℕ)
  | hit (p : V → W)
  | iso (p : W → W)

def check (s t : ℕ) : Tree → Bool
  | .branch i j l r => check (addPair s i j) t l && check s (addPair t i j) r
  | .tri i j k => s.testBit (index i j) && s.testBit (index i k) && s.testBit (index j k)
  | .gap p => decide ((∀ i, w (p i) = 2) ∧
      ∀ i j, i ≠ j → p i ≠ p j ∧ t.testBit (index (p i) (p j)) = true)
  | .star a p => decide ((∀ i, w (p i) = 2 ∧ s.testBit (index a (p i)) = true) ∧
      ∀ i j, i < j → p i ≠ p j)
  | .perm m n => decide (∀ i, digits n (digits m i) = i ∧ w (digits m i) = w i) &&
      improves s t (digits m) order
  | .hit p => decide (∀ i j, i < j → p i ≠ p j ∧
      (required i j = true → absent t (b (p i)) (b (p j))))
  | .iso p => decide ((∀ i j, i < j → p i ≠ p j) ∧
      ∀ i j, if exceptional (p i) (p j) then s.testBit (index (b i) (b j)) = true
        else absent t (b i) (b j))

set_option maxHeartbeats 1000000 in
lemma sound {Q : SimpleGraph V} (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset V, Q.IsIndepSet (A : Set V) → (∑ i ∈ A, w i) ≤ 7)
    (v : V ↪ V) (hv : ∀ i, w (v i) = w i) (hm : Best Q v)
    (c : Tree) (s t : ℕ)
    (hs : supports s fun i j => Q.Adj (v i) (v j))
    (hn : supports t fun i j => ¬ Q.Adj (v i) (v j))
    (hc : check s t c = true) : Goal Q v := by
  induction c generalizing s t with
  | branch i j l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp (show (check (addPair s i j) t l && check s (addPair t i j) r) = true from hc)
    by_cases h : Q.Adj (v i) (v j)
    · exact il _ _ (extend hs (a := i) (b := j) h h.symm) hn hl
    · exact ir _ _ hs (extend hn (a := i) (b := j) h (fun e => h e.symm)) hr
  | tri i j k =>
    simp only [check, Bool.and_eq_true_iff] at hc
    exact False.elim (ht _ (is3Clique_triple_iff.mpr
      ⟨hs i j hc.1.1, hs i k hc.1.2, hs j k hc.2⟩))
  | gap p =>
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin 4 ↪ V := ⟨p, inj p fun i j h => (hc.2 i j h.ne).1⟩
    exact False.elim (four hi (u.trans v)
      (fun i => (hv _).trans (hc.1 i))
      (fun i j h => hn _ _ (hc.2 i j h).2))
  | star a p =>
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin 4 ↪ V := ⟨p, inj p hc.2⟩
    exact False.elim (four hi (u.trans v)
      (fun i => (hv _).trans (hc.1 i).1)
      (fun i j _ h => ht _ (is3Clique_triple_iff.mpr
        ⟨hs a (p i) (hc.1 i).2, hs a (p j) (hc.1 j).2, h⟩)))
  | perm m n =>
    simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    let u : V ↪ V := ⟨digits m, Function.LeftInverse.injective
      (show Function.LeftInverse (digits n) (digits m) from fun i => (hc.1 i).1)⟩
    exact False.elim (not_lt_of_ge (hm (u.trans v) (fun i => (hv _).trans (hc.1 i).2))
      (improves_sound hs hn (digits m) order hc.2))
  | hit p =>
    simp only [check, decide_eq_true_eq] at hc
    refine Or.inl ⟨⟨p, inj p fun i j h => (hc i j h).1⟩, ?_⟩
    intro i j hij h
    change ¬ Q.Adj (v (b (p i))) (v (b (p j)))
    rcases (hc i j hij).2 h with he | he
    · rw [he]
      exact Q.loopless.irrefl _
    · exact hn _ _ he
  | iso p =>
    simp only [check, decide_eq_true_eq] at hc
    refine Or.inr ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp (inj p hc.1)), ?_⟩
    intro i j
    change Q.Adj (v (b i)) (v (b j)) ↔ exceptional (p i) (p j)
    have h := hc.2 i j
    by_cases he : exceptional (p i) (p j)
    · rw [if_pos he] at h
      exact iff_of_true (hs _ _ h) he
    rw [if_neg he] at h
    refine iff_of_false ?_ he
    rcases h with h | h
    · rw [h]
      exact Q.loopless.irrefl _
    · exact hn _ _ h

set_option maxHeartbeats 4000000 in
def certificate : Tree :=
 (.branch 0 1
  (.branch 0 2
   (.branch 0 3
    (.branch 0 4
     (.star 0 ![1,2,3,4])
     (.branch 0 5
      (.star 0 ![1,2,3,5])
      (.branch 0 6
       (.star 0 ![1,2,3,6])
       (.branch 0 7
        (.star 0 ![1,2,3,7])
        (.branch 1 2
         (.tri 0 1 2)
         (.branch 1 3
          (.tri 0 1 3)
          (.branch 1 4
           (.branch 1 5
            (.branch 1 6
             (.star 1 ![0,4,5,6])
             (.branch 1 7
              (.star 1 ![0,4,5,7])
              (.branch 2 3
               (.tri 0 2 3)
               (.branch 2 4
                (.branch 2 5
                 (.branch 2 6
                  (.star 2 ![0,4,5,6])
                  (.branch 2 7
                   (.star 2 ![0,4,5,7])
                   (.branch 3 4
                    (.branch 3 5
                     (.branch 3 6
                      (.star 3 ![0,4,5,6]) (.gap ![1,2,3,6]))
                     (.branch 3 6
                      (.branch 3 7
                       (.star 3 ![0,4,6,7]) (.gap ![1,2,3,7]))
                      (.gap ![1,2,3,6])))
                    (.branch 3 5
                     (.perm 9876453210 9876453210)
                     (.branch 3 6
                      (.branch 3 7
                       (.branch 4 5
                        (.tri 1 4 5)
                        (.branch 4 6
                         (.branch 4 7
                          (.star 4 ![1,2,6,7])
                          (.branch 5 6
                           (.perm 9873620541 9875216403)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 3 6 7) (.gap ![1,2,6,7]))
                            (.gap ![0,4,5,7]))))
                         (.branch 4 7
                          (.perm 9867543210 9867543210)
                          (.branch 5 6
                           (.perm 9876453210 9876453210) (.gap ![0,4,5,6])))))
                       (.gap ![1,2,3,7]))
                      (.gap ![1,2,3,6]))))))
                 (.branch 2 6
                  (.branch 2 7
                   (.star 2 ![0,4,6,7])
                   (.branch 3 4
                    (.perm 9876325401 9876325401)
                    (.branch 3 5
                     (.branch 3 6
                      (.branch 3 7
                       (.star 3 ![0,5,6,7]) (.gap ![1,2,3,7]))
                      (.branch 3 7
                       (.branch 4 5
                        (.tri 1 4 5)
                        (.branch 4 6
                         (.tri 2 4 6)
                         (.branch 4 7
                          (.branch 5 6
                           (.branch 5 7
                            (.tri 3 5 7)
                            (.branch 6 7
                             (.branch 0 8
                              (.branch 1 8
                               (.tri 0 1 8)
                               (.branch 2 8
                                (.tri 0 2 8)
                                (.branch 3 8
                                 (.tri 0 3 8)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 4 7 8) (.hit ![14,4,12,15,6,7,16,5,2,3])))
                                   (.branch 6 8
                                    (.perm 9835607124 9835607124)
                                    (.branch 7 8
                                     (.tri 4 7 8) (.hit ![14,4,12,15,6,7,16,5,2,3]))))
                                  (.branch 5 8
                                   (.perm 9867452310 9867452310)
                                   (.branch 6 8
                                    (.branch 7 8
                                     (.tri 6 7 8) (.hit ![6,2,10,7,14,15,16,3,4,5]))
                                    (.hit ![4,2,8,5,12,13,16,3,6,7])))))))
                              (.branch 1 8
                               (.perm 9867325401 9867325401)
                               (.branch 2 8
                                (.perm 9853716042 9853716042)
                                (.branch 3 8
                                 (.perm 9842617053 9835170642)
                                 (.branch 4 8
                                  (.perm 9835607124 9835607124)
                                  (.branch 5 8
                                   (.perm 9824706135 9853061724)
                                   (.branch 6 8
                                    (.perm 9810345276 9810345276) (.hit ![4,2,8,5,12,13,16,3,6,7]))))))))
                             (.branch 0 8
                              (.branch 1 8
                               (.tri 0 1 8)
                               (.branch 2 8
                                (.tri 0 2 8)
                                (.branch 3 8
                                 (.tri 0 3 8)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 4 7 8) (.hit ![14,4,12,15,6,7,16,5,2,3])))
                                   (.branch 6 8
                                    (.branch 7 8
                                     (.tri 4 7 8) (.hit ![6,2,10,7,14,15,16,3,4,5]))
                                    (.branch 7 8
                                     (.tri 4 7 8) (.hit ![14,4,12,15,6,7,16,5,2,3]))))
                                  (.branch 5 8
                                   (.perm 9867452310 9867452310)
                                   (.branch 6 8
                                    (.branch 7 8
                                     (.branch 0 9
                                      (.branch 1 9
                                       (.tri 0 1 9)
                                       (.branch 2 9
                                        (.tri 0 2 9)
                                        (.branch 3 9
                                         (.tri 0 3 9) (.hit ![14,16,17,15,6,7,4,5,2,3]))))
                                      (.branch 1 9
                                       (.branch 2 9
                                        (.perm 8967325401 8967325401)
                                        (.branch 3 9
                                         (.perm 8976234501 8976234501)
                                         (.branch 4 9
                                          (.tri 1 4 9)
                                          (.branch 5 9
                                           (.tri 1 5 9)
                                           (.branch 6 9
                                            (.branch 7 9
                                             (.branch 8 9
                                              (.tri 6 8 9) (.iso ![14,15,16,17,5,6,0,1,4,7,2,3,10,11,12,13,9,8]))
                                             (.hit ![8,0,4,9,14,15,17,1,10,11]))
                                            (.hit ![10,0,6,11,12,13,17,1,8,9]))))))
                                       (.branch 2 9
                                        (.branch 3 9
                                         (.branch 4 9
                                          (.tri 2 4 9)
                                          (.branch 5 9
                                           (.tri 3 5 9)
                                           (.branch 6 9
                                            (.tri 2 6 9)
                                            (.branch 7 9
                                             (.tri 3 7 9) (.hit ![12,8,14,13,10,11,17,9,0,1])))))
                                         (.branch 4 9
                                          (.tri 2 4 9)
                                          (.branch 5 9
                                           (.branch 6 9
                                            (.tri 2 6 9) (.hit ![2,6,0,3,8,9,17,7,12,13]))
                                           (.branch 6 9
                                            (.tri 2 6 9) (.hit ![10,0,6,11,12,13,17,1,8,9])))))
                                        (.branch 3 9
                                         (.perm 9867452310 9867452310) (.hit ![14,16,17,15,6,7,4,5,2,3])))))
                                     (.hit ![6,2,10,7,14,15,16,3,4,5]))
                                    (.hit ![4,2,8,5,12,13,16,3,6,7])))))))
                              (.branch 1 8
                               (.perm 9867325401 9867325401)
                               (.branch 2 8
                                (.branch 3 8
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.tri 3 5 8)
                                   (.branch 6 8
                                    (.tri 2 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8) (.hit ![12,8,14,13,10,11,16,9,0,1])))))
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 2 6 8) (.hit ![2,6,0,3,8,9,16,7,12,13]))
                                   (.branch 6 8
                                    (.tri 2 6 8) (.hit ![10,0,6,11,12,13,16,1,8,9])))))
                                (.branch 3 8
                                 (.perm 9867452310 9867452310)
                                 (.branch 4 8
                                  (.perm 9867325401 9867325401)
                                  (.branch 5 8
                                   (.perm 9876234501 9876234501)
                                   (.branch 6 8
                                    (.branch 7 8
                                     (.branch 0 9
                                      (.perm 8976543210 8976543210)
                                      (.branch 1 9
                                       (.perm 8967325401 8967325401)
                                       (.branch 2 9
                                        (.perm 8976543210 8976543210)
                                        (.branch 3 9
                                         (.perm 8967452310 8967452310) (.hit ![14,16,17,15,6,7,4,5,2,3])))))
                                     (.hit ![6,2,10,7,14,15,16,3,4,5]))
                                    (.hit ![4,2,8,5,12,13,16,3,6,7]))))))))))
                           (.gap ![0,4,5,6]))
                          (.branch 5 6
                           (.perm 9867452310 9867452310) (.gap ![0,4,5,6])))))
                       (.gap ![1,2,3,7])))
                     (.branch 3 6
                      (.perm 9875643120 9875643120)
                      (.branch 3 7
                       (.branch 4 5
                        (.tri 1 4 5)
                        (.branch 4 6
                         (.tri 2 4 6)
                         (.branch 4 7
                          (.branch 5 6
                           (.branch 5 7
                            (.perm 9863725041 9857316402)
                            (.branch 6 7
                             (.perm 9853716042 9853716042)
                             (.branch 0 8
                              (.branch 1 8
                               (.tri 0 1 8)
                               (.branch 2 8
                                (.tri 0 2 8)
                                (.branch 3 8
                                 (.tri 0 3 8)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 4 7 8) (.hit ![14,4,12,15,6,7,16,5,2,3])))
                                   (.branch 6 8
                                    (.perm 9875643120 9875643120) (.hit ![12,2,10,13,4,5,16,3,6,7])))
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8) (.hit ![4,2,8,5,12,13,16,3,6,7]))
                                   (.hit ![2,4,8,3,10,11,16,5,6,7]))))))
                              (.branch 1 8
                               (.perm 9867325401 9867325401)
                               (.branch 2 8
                                (.perm 9857316402 9863725041)
                                (.branch 3 8
                                 (.branch 4 8
                                  (.perm 9836507214 9836507214)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8) (.hit ![8,0,2,9,14,15,16,1,12,13])))
                                   (.branch 6 8
                                    (.perm 9875643120 9875643120)
                                    (.branch 7 8
                                     (.tri 3 7 8) (.hit ![12,8,14,13,10,11,16,9,0,1])))))
                                 (.branch 4 8
                                  (.perm 9836507214 9836507214)
                                  (.branch 5 8
                                   (.perm 9867325401 9867325401) (.hit ![2,4,8,3,10,11,16,5,6,7])))))))))
                           (.gap ![0,4,5,6]))
                          (.branch 5 6
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 5 6 7) (.gap ![0,4,6,7]))
                            (.gap ![0,4,5,7]))
                           (.gap ![0,4,5,6])))))
                       (.gap ![1,2,3,7]))))))
                  (.branch 2 7
                   (.perm 9867543210 9867543210)
                   (.branch 3 4
                    (.perm 9876325401 9876325401)
                    (.branch 3 5
                     (.branch 3 6
                      (.perm 9876452310 9876452310) (.gap ![1,2,3,6]))
                     (.branch 3 6
                      (.branch 3 7
                       (.branch 4 5
                        (.tri 1 4 5)
                        (.branch 4 6
                         (.perm 9876325401 9876325401)
                         (.branch 4 7
                          (.perm 9867325401 9867325401)
                          (.branch 5 6
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 3 6 7) (.gap ![0,4,6,7]))
                            (.gap ![0,4,5,7]))
                           (.gap ![0,4,5,6])))))
                       (.gap ![1,2,3,7]))
                      (.gap ![1,2,3,6])))))))
                (.branch 2 5
                 (.perm 9876453210 9876453210)
                 (.branch 2 6
                  (.branch 2 7
                   (.branch 3 4
                    (.perm 9876542310 9876542310)
                    (.branch 3 5
                     (.perm 9876452310 9876452310)
                     (.branch 3 6
                      (.perm 9854761320 9854762130)
                      (.branch 3 7
                       (.perm 9854671320 9845762130)
                       (.branch 4 5
                        (.tri 1 4 5) (.gap ![2,3,4,5]))))))
                   (.branch 3 4
                    (.perm 9876542310 9876542310)
                    (.branch 3 5
                     (.perm 9876452310 9876452310)
                     (.branch 3 6
                      (.branch 3 7
                       (.perm 9854761230 9854761230) (.gap ![1,2,3,7]))
                      (.branch 3 7
                       (.branch 4 5
                        (.tri 1 4 5) (.gap ![2,3,4,5]))
                       (.gap ![1,2,3,7]))))))
                  (.branch 2 7
                   (.perm 9867543210 9867543210)
                   (.branch 3 4
                    (.perm 9876542310 9876542310)
                    (.branch 3 5
                     (.perm 9876452310 9876452310)
                     (.branch 3 6
                      (.perm 9876542310 9876542310) (.gap ![1,2,3,6])))))))))))
            (.branch 1 6
             (.perm 9875643210 9875643210)
             (.branch 1 7
              (.perm 9865743210 9857643210)
              (.branch 2 3
               (.tri 0 2 3)
               (.branch 2 4
                (.branch 2 5
                 (.perm 9876543120 9876543120)
                 (.branch 2 6
                  (.perm 9875643120 9875643120)
                  (.branch 2 7
                   (.perm 9865743120 9857643120)
                   (.branch 3 4
                    (.branch 3 5
                     (.perm 9876542130 9876541320) (.gap ![1,2,3,5]))
                    (.branch 3 5
                     (.branch 3 6
                      (.perm 9874652130 9875461320) (.gap ![1,2,3,6]))
                     (.gap ![1,2,3,5]))))))
                (.branch 2 5
                 (.branch 2 6
                  (.perm 9874653120 9875463120)
                  (.branch 2 7
                   (.perm 9864753120 9857463120)
                   (.branch 3 4
                    (.perm 9876542310 9876542310)
                    (.branch 3 5
                     (.perm 9876451320 9876452130)
                     (.branch 3 6
                      (.branch 3 7
                       (.perm 9854762130 9854761320) (.gap ![1,2,3,7]))
                      (.gap ![1,2,3,6]))))))
                 (.branch 2 6
                  (.perm 9875643210 9875643210)
                  (.branch 2 7
                   (.perm 9865743210 9857643210)
                   (.branch 3 4
                    (.perm 9876542310 9876542310)
                    (.branch 3 5
                     (.perm 9876542310 9876542310) (.gap ![1,2,3,5])))))))))))
           (.branch 1 5
            (.perm 9876453210 9876453210)
            (.branch 1 6
             (.perm 9875463210 9874653210)
             (.branch 1 7
              (.perm 9865473210 9847653210)
              (.branch 2 3
               (.tri 0 2 3)
               (.branch 2 4
                (.perm 9876543120 9876543120)
                (.branch 2 5
                 (.perm 9876453120 9876453120)
                 (.branch 2 6
                  (.perm 9875463120 9874653120)
                  (.branch 2 7
                   (.perm 9865473120 9847653120)
                   (.branch 3 4
                    (.perm 9876542130 9876541320) (.gap ![1,2,3,4])))))))))))))))))
    (.branch 0 4
     (.perm 9876534210 9876534210)
     (.branch 0 5
      (.perm 9876435210 9876354210)
      (.branch 0 6
       (.perm 9875436210 9873654210)
       (.branch 0 7
        (.perm 9865437210 9837654210)
        (.branch 1 2
         (.tri 0 1 2)
         (.branch 1 3
          (.branch 1 4
           (.perm 9876524301 9876532401)
           (.branch 1 5
            (.perm 9876425301 9876352401)
            (.branch 1 6
             (.perm 9875426301 9873652401)
             (.branch 1 7
              (.perm 9865427301 9837652401)
              (.branch 2 3
               (.branch 2 4
                (.perm 9876514302 9876532041)
                (.branch 2 5
                 (.perm 9876415302 9876352041)
                 (.branch 2 6
                  (.perm 9875416302 9873652041)
                  (.branch 2 7
                   (.perm 9865417302 9837652041)
                   (.branch 3 4
                    (.perm 9876504213 9876530214)
                    (.branch 3 5
                     (.perm 9876405213 9876350214)
                     (.branch 3 6
                      (.perm 9875406213 9873650214)
                      (.branch 3 7
                       (.perm 9865407213 9837650214)
                       (.branch 4 5
                        (.branch 4 6
                         (.branch 4 7
                          (.perm 9832107654 9832107654) (.gap ![0,3,4,7]))
                         (.gap ![0,3,4,6]))
                        (.gap ![0,3,4,5]))))))))))
               (.branch 2 4
                (.branch 2 5
                 (.perm 9876315402 9876325041)
                 (.branch 2 6
                  (.perm 9875316402 9873625041)
                  (.branch 2 7
                   (.perm 9865317402 9837625041)
                   (.branch 3 4
                    (.branch 3 5
                     (.perm 9876205413 9876320514)
                     (.branch 3 6
                      (.perm 9875206413 9873620514)
                      (.branch 3 7
                       (.perm 9865207413 9837620514)
                       (.branch 4 5
                        (.perm 9876105324 9876302154)
                        (.branch 4 6
                         (.perm 9875106324 9873602154)
                         (.branch 4 7
                          (.perm 9865107324 9837602154)
                          (.branch 5 6
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 5 6 7) (.gap ![0,3,6,7]))
                            (.gap ![0,3,5,7]))
                           (.gap ![0,3,5,6]))))))))
                    (.branch 3 5
                     (.branch 3 6
                      (.perm 9874206513 9873260514)
                      (.branch 3 7
                       (.perm 9864207513 9837260514)
                       (.branch 4 5
                        (.branch 4 6
                         (.perm 9873106524 9873206154) (.gap ![0,3,4,6]))
                        (.branch 4 6
                         (.branch 4 7
                          (.perm 9853107624 9832706154) (.gap ![0,3,4,7]))
                         (.gap ![0,3,4,6])))))
                     (.branch 3 6
                      (.perm 9875643210 9875643210)
                      (.branch 3 7
                       (.perm 9865743210 9857643210)
                       (.branch 4 5
                        (.perm 9876534120 9876534120) (.gap ![0,3,4,5])))))))))
                (.branch 2 5
                 (.perm 9876453210 9876453210)
                 (.branch 2 6
                  (.perm 9875463210 9874653210)
                  (.branch 2 7
                   (.perm 9865473210 9847653210)
                   (.branch 3 4
                    (.perm 9876542301 9876542301)
                    (.branch 3 5
                     (.perm 9876452301 9876452301)
                     (.branch 3 6
                      (.perm 9875462301 9874652301)
                      (.branch 3 7
                       (.perm 9865472301 9847652301)
                       (.branch 4 5
                        (.branch 4 6
                         (.branch 4 7
                          (.perm 9832107654 9832107654) (.gap ![0,3,4,7]))
                         (.gap ![0,3,4,6]))
                        (.gap ![0,3,4,5])))))))))))))))
          (.branch 1 4
           (.perm 9876534210 9876534210)
           (.branch 1 5
            (.perm 9876435210 9876354210)
            (.branch 1 6
             (.perm 9875436210 9873654210)
             (.branch 1 7
              (.perm 9865437210 9837654210)
              (.branch 2 3
               (.perm 9876543120 9876543120)
               (.branch 2 4
                (.perm 9876534120 9876534120)
                (.branch 2 5
                 (.perm 9876435120 9876354120)
                 (.branch 2 6
                  (.perm 9875436120 9873654120)
                  (.branch 2 7
                   (.perm 9865437120 9837654120)
                   (.branch 3 4
                    (.branch 3 5
                     (.branch 3 6
                      (.perm 9872106543 9873210654) (.gap ![1,2,3,6]))
                     (.gap ![1,2,3,5]))
                    (.gap ![1,2,3,4]))))))))))))))))))
   (.branch 0 3
    (.perm 9876542310 9876542310)
    (.branch 0 4
     (.perm 9876532410 9876524310)
     (.branch 0 5
      (.perm 9876432510 9876254310)
      (.branch 0 6
       (.perm 9875432610 9872654310)
       (.branch 0 7
        (.perm 9865432710 9827654310)
        (.branch 1 2
         (.perm 9876543201 9876543201)
         (.branch 1 3
          (.perm 9876542301 9876542301)
          (.branch 1 4
           (.perm 9876532401 9876524301)
           (.branch 1 5
            (.perm 9876432501 9876254301)
            (.branch 1 6
             (.perm 9875432601 9872654301)
             (.branch 1 7
              (.perm 9865432701 9827654301)
              (.branch 2 3
               (.branch 2 4
                (.perm 9876510432 9876521043)
                (.branch 2 5
                 (.perm 9876410532 9876251043)
                 (.branch 2 6
                  (.perm 9875410632 9872651043)
                  (.branch 2 7
                   (.perm 9865410732 9827651043)
                   (.branch 3 4
                    (.perm 9876510423 9876520143)
                    (.branch 3 5
                     (.perm 9876410523 9876250143)
                     (.branch 3 6
                      (.perm 9875410623 9872650143)
                      (.branch 3 7
                       (.perm 9865410723 9827650143)
                       (.branch 4 5
                        (.branch 4 6
                         (.perm 9873210654 9872106543) (.gap ![0,2,4,6]))
                        (.gap ![0,2,4,5]))))))))))
               (.branch 2 4
                (.perm 9876534210 9876534210)
                (.branch 2 5
                 (.perm 9876435210 9876354210)
                 (.branch 2 6
                  (.perm 9875436210 9873654210)
                  (.branch 2 7
                   (.perm 9865437210 9837654210)
                   (.branch 3 4
                    (.perm 9876524310 9876532410) (.gap ![0,2,3,4])))))))))))))))))))
  (.branch 0 2
   (.perm 9876543120 9876543120)
   (.branch 0 3
    (.perm 9876542130 9876541320)
    (.branch 0 4
     (.perm 9876532140 9876514320)
     (.branch 0 5
      (.perm 9876432150 9876154320)
      (.branch 0 6
       (.perm 9875432160 9871654320)
       (.branch 0 7
        (.perm 9865432170 9817654320)
        (.branch 1 2
         (.perm 9876543021 9876543102)
         (.branch 1 3
          (.perm 9876542031 9876541302)
          (.branch 1 4
           (.perm 9876532041 9876514302)
           (.branch 1 5
            (.perm 9876432051 9876154302)
            (.branch 1 6
             (.perm 9875432061 9871654302)
             (.branch 1 7
              (.perm 9865432071 9817654302)
              (.branch 2 3
               (.perm 9876541032 9876541032) (.gap ![0,1,2,3])))))))))))))))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma verified : check 0 0 certificate = true := by decide +kernel

lemma solution {Q : SimpleGraph V} (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset V, Q.IsIndepSet (A : Set V) → (∑ i ∈ A, w i) ≤ 7) : Goal Q id := by
  obtain ⟨v,hv,hm⟩ := choose Q
  exact raiseLabels v hv (sound ht hi v hv hm _ _ _ (by simp [supports]) (by simp [supports]) verified)

end DoubledEight

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
  dsimp only
  intro Q ht _ hi
  rcases DoubledEight.solution ht.1 hi with ⟨f,h⟩ | h
  · refine Or.inl ⟨f, fun i j hij hm => h i j hij ?_⟩
    simp only [DoubledEight.required, hm, Bool.not_false]
  · exact Or.inr h
