import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Polymath45
-- H2 := ∀ n:Nat,∀ hlo:10≤n,∀ hhi:n≤12,   let w (i:Fin n):Nat:=if i.val<18-n then 2 else 1   let b (x:Fin 18):Fin n:=⟨if x.val<2*(18-n) then x.val/2 else x.val-(18-n),by split <;> omega⟩   ∀ Q:SimpleGraph (Fin n),Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q→   (∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)→   (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6)→   (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6)→   ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j)


/-!
Put all the doubled vertices first. Choose labels maximizing a binary adjacency
string among the permutations that preserve weights. A branch checks one pair
and every leaf has an explicit witness. A triangle or an independent set of
weight at least seven is impossible. A neighbourhood of weight at least seven
is also impossible, since a neighbourhood is independent. Other leaves
either exhibit a larger adjacency string or give the requested embedding.

The certificates for orders ten and eleven use no embedding leaves. The one
for order twelve uses fifteen. Maximality, distinct neighbourhoods and the
extra degree bounds are not needed.
-/

namespace SixWeight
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
lemma raiseLabels {Q : SimpleGraph (Fin n)} {hn : 10 ≤ n} (hhi : n ≤ 12)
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

def index (a b : (Fin n)) : ℕ := 12 * a.val + b.val

def addPair (s : ℕ) (a b : (Fin n)) := (s ||| 2 ^ index a b) ||| 2 ^ index b a

def supports (s : ℕ) (R : (Fin n) → (Fin n) → Prop) : Prop :=
  ∀ i j, s.testBit (index i j) = true → R i j

lemma extend (hhi : n ≤ 12) {s : ℕ} {R : (Fin n) → (Fin n) → Prop} (h : supports s R) {a b : (Fin n)}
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

inductive Tree (n : ℕ) where
  | branch (a b : Fin n) (yes no : Tree n)
  | tri (a b c : Fin n)
  | gap (k : ℕ) (p : Fin k → Fin n)
  | star (a : Fin n) (k : ℕ) (p : Fin k → Fin n)
  | perm (m r : ℕ)
  | hit (p : Fin 10 → W)

def check (hn : 10 ≤ n) (order : List (Pair n)) (s t : ℕ) : Tree n → Bool
  | .branch i j l r => check hn order (addPair s i j) t l && check hn order s (addPair t i j) r
  | .tri i j k => s.testBit (index i j) && s.testBit (index i k) && s.testBit (index j k)
  | .gap _ p => decide ((7 ≤ ∑ i, w (p i)) ∧
      ∀ i j, i ≠ j → p i ≠ p j ∧ t.testBit (index (p i) (p j)) = true)
  | .star a _ p => decide ((7 ≤ ∑ i, w (p i)) ∧ (∀ i, s.testBit (index a (p i)) = true) ∧
      ∀ i j, i < j → p i ≠ p j)
  | .perm m r => decide (∀ i, digits hn r (digits hn m i) = i ∧ w (digits hn m i) = w i) &&
      improves s t (digits hn m) order
  | .hit p => decide (∀ i j, i < j → p i ≠ p j ∧
      (required i j = true → absent t (b hn (p i)) (b hn (p j))))

set_option maxHeartbeats 1600000 in
lemma sound {Q : SimpleGraph (Fin n)} {hl : 10 ≤ n} (hu : n ≤ 12) (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset (Fin n), Q.IsIndepSet (A : Set (Fin n)) → (∑ i ∈ A, w i) ≤ 6)
    (order : List (Pair n)) (v : Fin n ↪ Fin n) (hv : ∀ i, w (v i) = w i) (hm : Best order Q v)
    (c : Tree n) (s t : ℕ)
    (hs : supports s fun i j => Q.Adj (v i) (v j))
    (hn : supports t fun i j => ¬ Q.Adj (v i) (v j))
    (hc : check hl order s t c = true) : Goal hl Q v := by
  induction c generalizing s t with
  | branch i j l r il ir =>
    obtain ⟨hl',hr⟩ := Bool.and_eq_true_iff.mp
      (show (check hl order (addPair s i j) t l && check hl order s (addPair t i j) r) = true from hc)
    by_cases h : Q.Adj (v i) (v j)
    · exact il _ _ (extend hu hs (a := i) (b := j) h h.symm) hn hl'
    · exact ir _ _ hs (extend hu hn (a := i) (b := j) h (fun e => h e.symm)) hr
  | tri i j k =>
    simp only [check, Bool.and_eq_true_iff] at hc
    exact False.elim (ht _ (is3Clique_triple_iff.mpr
      ⟨hs i j hc.1.1, hs i k hc.1.2, hs j k hc.2⟩))
  | gap k p =>
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin k ↪ Fin n := ⟨p, inj p fun i j h => (hc.2 i j h.ne).1⟩
    refine False.elim (heavy hi (u.trans v) ?_ (fun i j h => hn _ _ (hc.2 i j h).2))
    change 7 ≤ ∑ i, w (v (p i))
    simpa only [hv] using hc.1
  | star a k p =>
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin k ↪ Fin n := ⟨p, inj p hc.2.2⟩
    refine False.elim (heavy hi (u.trans v) ?_
      (fun i j _ h => ht _ (is3Clique_triple_iff.mpr
        ⟨hs a (p i) (hc.2.1 i), hs a (p j) (hc.2.1 j), h⟩)))
    change 7 ≤ ∑ i, w (v (p i))
    simpa only [hv] using hc.1
  | perm m r =>
    simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    let u : Fin n ↪ Fin n := ⟨digits hl m, Function.LeftInverse.injective
      (show Function.LeftInverse (digits hl r) (digits hl m) from fun i => (hc.1 i).1)⟩
    exact False.elim (not_lt_of_ge (hm (u.trans v) (fun i => (hv _).trans (hc.1 i).2))
      (improves_sound hs hn (digits hl m) order hc.2))
  | hit p =>
    simp only [check, decide_eq_true_eq] at hc
    refine ⟨⟨p, inj p fun i j h => (hc i j h).1⟩, ?_⟩
    intro i j hij h
    change ¬ Q.Adj (v (b hl (p i))) (v (b hl (p j)))
    rcases (hc i j hij).2 h with he | he
    · rw [he]
      exact Q.loopless.irrefl _
    · exact hn _ _ he

lemma solution {Q : SimpleGraph (Fin n)} {hl : 10 ≤ n} (hu : n ≤ 12) (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset (Fin n), Q.IsIndepSet (A : Set (Fin n)) → (∑ i ∈ A, w i) ≤ 6)
    (order : List (Pair n)) (c : Tree n) (hc : check hl order 0 0 c = true) : Goal hl Q id := by
  obtain ⟨v,hv,hm⟩ := choose order Q
  exact raiseLabels hu v hv (sound hu ht hi order v hv hm _ _ _ (by simp [supports]) (by simp [supports]) hc)

def order10 : List (Pair 10) := [
  (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),
  (1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),
  (2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),
  (4,7),(5,6),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),
  (4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),
  (4,9),(5,9),(6,9),(7,9),(8,9)]

set_option maxHeartbeats 16000000 in
def cert10 : Tree 10 :=
 (.branch 0 1
  (.branch 0 2
   (.branch 0 3
    (.branch 0 4
     (.star 0 4 ![1,2,3,4])
     (.branch 0 5
      (.star 0 4 ![1,2,3,5])
      (.branch 0 6
       (.star 0 4 ![1,2,3,6])
       (.branch 0 7
        (.star 0 4 ![1,2,3,7])
        (.branch 1 2
         (.tri 0 1 2)
         (.branch 1 3
          (.tri 0 1 3)
          (.branch 1 4
           (.branch 1 5
            (.branch 1 6
             (.star 1 4 ![0,4,5,6])
             (.branch 1 7
              (.star 1 4 ![0,4,5,7])
              (.branch 2 3
               (.tri 0 2 3)
               (.branch 2 4
                (.branch 2 5
                 (.branch 2 6
                  (.star 2 4 ![0,4,5,6])
                  (.branch 2 7
                   (.star 2 4 ![0,4,5,7])
                   (.branch 3 6
                    (.branch 3 7
                     (.branch 6 7
                      (.tri 3 6 7) (.gap 4 ![1,2,6,7]))
                     (.gap 4 ![1,2,3,7]))
                    (.gap 4 ![1,2,3,6]))))
                 (.branch 2 6
                  (.branch 4 5
                   (.tri 1 4 5)
                   (.branch 4 6
                    (.tri 2 4 6)
                    (.branch 4 7
                     (.branch 5 6
                      (.branch 0 8
                       (.star 0 4 ![1,2,3,8])
                       (.branch 4 8
                        (.star 4 4 ![1,2,7,8])
                        (.branch 5 8
                         (.branch 6 8
                          (.tri 5 6 8) (.gap 4 ![0,4,6,8]))
                         (.gap 4 ![0,4,5,8]))))
                      (.gap 4 ![0,4,5,6]))
                     (.branch 5 6
                      (.branch 5 7
                       (.branch 6 7
                        (.tri 5 6 7) (.gap 4 ![0,4,6,7]))
                       (.gap 4 ![0,4,5,7]))
                      (.gap 4 ![0,4,5,6])))))
                  (.branch 2 7
                   (.perm 0x9867543210 0x9867543210)
                   (.branch 3 6
                    (.branch 3 7
                     (.branch 4 6
                      (.perm 0x9876325401 0x9876325401)
                      (.branch 4 7
                       (.perm 0x9867325401 0x9867325401)
                       (.branch 6 7
                        (.tri 3 6 7) (.gap 4 ![0,4,6,7]))))
                     (.gap 4 ![1,2,3,7]))
                    (.gap 4 ![1,2,3,6])))))
                (.branch 2 5
                 (.perm 0x9876453210 0x9876453210)
                 (.branch 3 4
                  (.perm 0x9876542310 0x9876542310)
                  (.branch 3 5
                   (.perm 0x9876452310 0x9876452310)
                   (.branch 4 5
                    (.tri 1 4 5) (.gap 4 ![2,3,4,5])))))))))
            (.branch 1 6
             (.perm 0x9875643210 0x9875643210)
             (.branch 1 7
              (.perm 0x9865743210 0x9857643210)
              (.branch 2 3
               (.tri 0 2 3)
               (.branch 2 4
                (.branch 2 5
                 (.perm 0x9876543120 0x9876543120)
                 (.branch 2 6
                  (.perm 0x9875643120 0x9875643120)
                  (.branch 3 5
                   (.branch 3 6
                    (.perm 0x9874652130 0x9875461320) (.gap 4 ![1,2,3,6]))
                   (.gap 4 ![1,2,3,5]))))
                (.branch 2 5
                 (.branch 2 6
                  (.perm 0x9874653120 0x9875463120)
                  (.branch 2 7
                   (.perm 0x9864753120 0x9857463120)
                   (.branch 3 6
                    (.branch 3 7
                     (.perm 0x9854762130 0x9854761320) (.gap 4 ![1,2,3,7]))
                    (.gap 4 ![1,2,3,6]))))
                 (.branch 3 5
                  (.perm 0x9876542310 0x9876542310) (.gap 4 ![1,2,3,5]))))))))
           (.branch 2 3
            (.tri 0 2 3)
            (.branch 2 4
             (.perm 0x9876543120 0x9876543120)
             (.branch 3 4
              (.perm 0x9876542130 0x9876541320) (.gap 4 ![1,2,3,4])))))))))))
    (.branch 0 4
     (.perm 0x9876534210 0x9876534210)
     (.branch 0 5
      (.perm 0x9876435210 0x9876354210)
      (.branch 0 6
       (.perm 0x9875436210 0x9873654210)
       (.branch 0 7
        (.perm 0x9865437210 0x9837654210)
        (.branch 1 2
         (.tri 0 1 2)
         (.branch 1 3
          (.branch 1 4
           (.perm 0x9876524301 0x9876532401)
           (.branch 1 5
            (.perm 0x9876425301 0x9876352401)
            (.branch 1 6
             (.perm 0x9875426301 0x9873652401)
             (.branch 1 7
              (.perm 0x9865427301 0x9837652401)
              (.branch 2 3
               (.branch 3 4
                (.perm 0x9876504213 0x9876530214)
                (.branch 3 5
                 (.perm 0x9876405213 0x9876350214)
                 (.branch 3 6
                  (.perm 0x9875406213 0x9873650214)
                  (.branch 3 7
                   (.perm 0x9865407213 0x9837650214)
                   (.branch 4 5
                    (.branch 4 6
                     (.branch 4 7
                      (.perm 0x9832107654 0x9832107654) (.gap 4 ![0,3,4,7]))
                     (.gap 4 ![0,3,4,6]))
                    (.gap 4 ![0,3,4,5]))))))
               (.branch 2 4
                (.branch 2 5
                 (.perm 0x9876315402 0x9876325041)
                 (.branch 2 6
                  (.perm 0x9875316402 0x9873625041)
                  (.branch 2 7
                   (.perm 0x9865317402 0x9837625041)
                   (.branch 3 4
                    (.branch 3 5
                     (.perm 0x9876205413 0x9876320514)
                     (.branch 3 6
                      (.perm 0x9875206413 0x9873620514)
                      (.branch 3 7
                       (.perm 0x9865207413 0x9837620514)
                       (.branch 5 6
                        (.branch 5 7
                         (.branch 6 7
                          (.tri 5 6 7) (.gap 4 ![0,3,6,7]))
                         (.gap 4 ![0,3,5,7]))
                        (.gap 4 ![0,3,5,6])))))
                    (.branch 3 5
                     (.branch 3 6
                      (.perm 0x9874206513 0x9873260514)
                      (.branch 3 7
                       (.perm 0x9864207513 0x9837260514)
                       (.branch 4 6
                        (.branch 4 7
                         (.perm 0x9853107624 0x9832706154) (.gap 4 ![0,3,4,7]))
                        (.gap 4 ![0,3,4,6]))))
                     (.branch 4 5
                      (.perm 0x9876534120 0x9876534120) (.gap 4 ![0,3,4,5])))))))
                (.branch 3 4
                 (.perm 0x9876542301 0x9876542301)
                 (.branch 3 5
                  (.perm 0x9876452301 0x9876452301)
                  (.branch 3 6
                   (.perm 0x9875462301 0x9874652301)
                   (.branch 3 7
                    (.perm 0x9865472301 0x9847652301)
                    (.branch 4 5
                     (.branch 4 6
                      (.branch 4 7
                       (.perm 0x9832107654 0x9832107654) (.gap 4 ![0,3,4,7]))
                      (.gap 4 ![0,3,4,6]))
                     (.gap 4 ![0,3,4,5]))))))))))))
          (.branch 1 4
           (.perm 0x9876534210 0x9876534210)
           (.branch 1 5
            (.perm 0x9876435210 0x9876354210)
            (.branch 1 6
             (.perm 0x9875436210 0x9873654210)
             (.branch 2 3
              (.perm 0x9876543120 0x9876543120)
              (.branch 2 4
               (.perm 0x9876534120 0x9876534120)
               (.branch 2 5
                (.perm 0x9876435120 0x9876354120)
                (.branch 2 6
                 (.perm 0x9875436120 0x9873654120)
                 (.branch 3 4
                  (.branch 3 5
                   (.branch 3 6
                    (.perm 0x9872106543 0x9873210654) (.gap 4 ![1,2,3,6]))
                   (.gap 4 ![1,2,3,5]))
                  (.gap 4 ![1,2,3,4]))))))))))))))))
   (.branch 0 3
    (.perm 0x9876542310 0x9876542310)
    (.branch 0 4
     (.perm 0x9876532410 0x9876524310)
     (.branch 0 5
      (.perm 0x9876432510 0x9876254310)
      (.branch 0 6
       (.perm 0x9875432610 0x9872654310)
       (.branch 1 2
        (.perm 0x9876543201 0x9876543201)
        (.branch 1 3
         (.perm 0x9876542301 0x9876542301)
         (.branch 1 4
          (.perm 0x9876532401 0x9876524301)
          (.branch 2 3
           (.branch 2 4
            (.perm 0x9876510432 0x9876521043)
            (.branch 2 5
             (.perm 0x9876410532 0x9876251043)
             (.branch 2 6
              (.perm 0x9875410632 0x9872651043)
              (.branch 4 5
               (.branch 4 6
                (.perm 0x9873210654 0x9872106543) (.gap 4 ![0,2,4,6]))
               (.gap 4 ![0,2,4,5])))))
           (.branch 2 4
            (.perm 0x9876534210 0x9876534210)
            (.branch 3 4
             (.perm 0x9876524310 0x9876532410) (.gap 4 ![0,2,3,4]))))))))))))
  (.branch 0 2
   (.perm 0x9876543120 0x9876543120)
   (.branch 0 3
    (.perm 0x9876542130 0x9876541320)
    (.branch 1 2
     (.perm 0x9876543021 0x9876543102)
     (.branch 1 3
      (.perm 0x9876542031 0x9876541302)
      (.branch 2 3
       (.perm 0x9876541032 0x9876541032) (.gap 4 ![0,1,2,3])))))))

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
lemma check10 : check (n := 10) (by decide) order10 0 0 cert10 = true := by decide +kernel

def order11 : List (Pair 11) := [
  (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),
  (1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),
  (3,5),(3,6),(4,5),(4,6),(5,6),(0,7),(1,7),(2,7),
  (3,7),(4,7),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),
  (4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),
  (4,9),(5,9),(6,9),(7,9),(8,9),(0,10),(1,10),(2,10),
  (3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]

set_option maxHeartbeats 16000000 in
def cert11 : Tree 11 :=
 (.branch 0 1
  (.branch 0 2
   (.branch 0 3
    (.branch 0 4
     (.star 0 4 ![1,2,3,4])
     (.branch 0 5
      (.star 0 4 ![1,2,3,5])
      (.branch 0 6
       (.star 0 4 ![1,2,3,6])
       (.branch 1 2
        (.tri 0 1 2)
        (.branch 1 3
         (.tri 0 1 3)
         (.branch 1 4
          (.branch 1 5
           (.branch 1 6
            (.star 1 4 ![0,4,5,6])
            (.branch 2 3
             (.tri 0 2 3)
             (.branch 2 4
              (.branch 2 5
               (.branch 2 6
                (.star 2 4 ![0,4,5,6])
                (.branch 3 6
                 (.branch 1 7
                  (.star 1 4 ![0,4,5,7])
                  (.branch 2 7
                   (.star 2 4 ![0,4,5,7])
                   (.branch 3 7
                    (.branch 6 7
                     (.tri 3 6 7) (.gap 4 ![1,2,6,7]))
                    (.gap 4 ![1,2,3,7]))))
                 (.gap 4 ![1,2,3,6])))
               (.branch 2 6
                (.branch 4 5
                 (.tri 1 4 5)
                 (.branch 4 6
                  (.tri 2 4 6)
                  (.branch 5 6
                   (.branch 0 7
                    (.star 0 4 ![1,2,3,7])
                    (.branch 4 7
                     (.branch 0 8
                      (.star 0 4 ![1,2,3,8])
                      (.branch 4 8
                       (.branch 0 9
                        (.star 0 4 ![1,2,3,9])
                        (.branch 4 9
                         (.star 4 5 ![1,2,7,8,9])
                         (.branch 5 9
                          (.branch 6 9
                           (.tri 5 6 9) (.gap 4 ![0,4,6,9]))
                          (.gap 4 ![0,4,5,9]))))
                       (.branch 5 8
                        (.branch 6 8
                         (.tri 5 6 8) (.gap 4 ![0,4,6,8]))
                        (.gap 4 ![0,4,5,8]))))
                     (.branch 5 7
                      (.branch 6 7
                       (.tri 5 6 7) (.gap 4 ![0,4,6,7]))
                      (.gap 4 ![0,4,5,7]))))
                   (.gap 4 ![0,4,5,6]))))
                (.branch 3 4
                 (.perm 0xa9876325401 0xa9876325401)
                 (.branch 3 6
                  (.branch 4 5
                   (.tri 1 4 5)
                   (.branch 4 6
                    (.perm 0xa9876325401 0xa9876325401)
                    (.branch 5 6
                     (.branch 0 7
                      (.star 0 4 ![1,2,3,7])
                      (.branch 1 7
                       (.star 1 4 ![0,4,5,7])
                       (.branch 2 7
                        (.branch 4 7
                         (.tri 2 4 7)
                         (.branch 5 7
                          (.branch 6 7
                           (.tri 5 6 7) (.gap 4 ![0,4,6,7]))
                          (.gap 4 ![0,4,5,7])))
                        (.branch 3 7
                         (.branch 4 7
                          (.perm 0xa9876325401 0xa9876325401)
                          (.branch 6 7
                           (.tri 3 6 7) (.gap 4 ![0,4,6,7])))
                         (.gap 4 ![1,2,3,7])))))
                     (.gap 4 ![0,4,5,6]))))
                  (.gap 4 ![1,2,3,6])))))
              (.branch 2 5
               (.perm 0xa9876453210 0xa9876453210)
               (.branch 3 4
                (.perm 0xa9876542310 0xa9876542310)
                (.branch 3 5
                 (.perm 0xa9876452310 0xa9876452310)
                 (.branch 4 5
                  (.tri 1 4 5) (.gap 4 ![2,3,4,5]))))))))
           (.branch 1 6
            (.perm 0xa9875643210 0xa9875643210)
            (.branch 2 3
             (.tri 0 2 3)
             (.branch 2 4
              (.branch 2 5
               (.perm 0xa9876543120 0xa9876543120)
               (.branch 2 6
                (.perm 0xa9875643120 0xa9875643120)
                (.branch 3 5
                 (.branch 3 6
                  (.perm 0xa9874652130 0xa9875461320) (.gap 4 ![1,2,3,6]))
                 (.gap 4 ![1,2,3,5]))))
              (.branch 2 5
               (.branch 2 6
                (.perm 0xa9874653120 0xa9875463120)
                (.branch 3 4
                 (.perm 0xa9876542310 0xa9876542310)
                 (.branch 3 5
                  (.perm 0xa9876451320 0xa9876452130)
                  (.branch 3 6
                   (.branch 4 5
                    (.branch 4 6
                     (.branch 5 6
                      (.tri 4 5 6)
                      (.branch 0 7
                       (.star 0 4 ![1,2,3,7])
                       (.branch 1 7
                        (.branch 2 7
                         (.branch 3 7
                          (.branch 5 7
                           (.tri 2 5 7)
                           (.branch 6 7
                            (.tri 3 6 7) (.gap 4 ![0,5,6,7])))
                          (.branch 4 7
                           (.tri 1 4 7)
                           (.branch 5 7
                            (.tri 2 5 7)
                            (.branch 6 7
                             (.branch 0 8
                              (.star 0 4 ![1,2,3,8])
                              (.branch 1 8
                               (.branch 2 8
                                (.branch 1 9
                                 (.star 1 5 ![0,4,7,8,9])
                                 (.branch 2 9
                                  (.star 2 5 ![0,5,7,8,9])
                                  (.branch 3 9
                                   (.branch 6 9
                                    (.tri 3 6 9) (.gap 4 ![1,2,6,9]))
                                   (.gap 4 ![1,2,3,9]))))
                                (.branch 3 8
                                 (.branch 4 8
                                  (.tri 1 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 0 9
                                     (.star 0 4 ![1,2,3,9])
                                     (.branch 1 9
                                      (.star 1 5 ![0,4,7,8,9])
                                      (.branch 2 9
                                       (.branch 3 9
                                        (.branch 5 9
                                         (.tri 2 5 9)
                                         (.branch 6 9
                                          (.tri 3 6 9) (.gap 4 ![0,5,6,9])))
                                        (.branch 5 9
                                         (.tri 2 5 9) (.gap 4 ![1,3,5,9])))
                                       (.branch 3 9
                                        (.perm 0xa9785642310 0xa9785642310) (.gap 4 ![1,2,3,9]))))))
                                   (.branch 6 8
                                    (.tri 3 6 8) (.gap 4 ![0,5,6,8]))))
                                 (.branch 4 8
                                  (.tri 1 4 8) (.gap 4 ![2,3,4,8]))))
                               (.branch 2 8
                                (.branch 3 8
                                 (.branch 5 8
                                  (.tri 2 5 8)
                                  (.branch 6 8
                                   (.tri 3 6 8) (.gap 4 ![0,5,6,8])))
                                 (.branch 5 8
                                  (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                                (.branch 3 8
                                 (.branch 6 8
                                  (.tri 3 6 8) (.gap 4 ![1,2,6,8]))
                                 (.gap 4 ![1,2,3,8])))))
                             (.gap 4 ![0,5,6,7])))))
                         (.branch 3 7
                          (.perm 0xa9875642310 0xa9875642310)
                          (.branch 4 7
                           (.tri 1 4 7) (.gap 4 ![2,3,4,7]))))
                        (.branch 2 7
                         (.branch 3 7
                          (.branch 5 7
                           (.tri 2 5 7)
                           (.branch 6 7
                            (.tri 3 6 7) (.gap 4 ![0,5,6,7])))
                          (.branch 5 7
                           (.tri 2 5 7) (.gap 4 ![1,3,5,7])))
                         (.branch 3 7
                          (.perm 0xa9875642310 0xa9875642310) (.gap 4 ![1,2,3,7]))))))
                     (.branch 5 6
                      (.perm 0xa9876453120 0xa9876453120)
                      (.branch 0 7
                       (.star 0 4 ![1,2,3,7])
                       (.branch 1 7
                        (.branch 2 7
                         (.branch 4 7
                          (.tri 1 4 7)
                          (.branch 5 7
                           (.tri 2 5 7)
                           (.branch 0 8
                            (.star 0 4 ![1,2,3,8])
                            (.branch 1 8
                             (.branch 2 8
                              (.branch 0 9
                               (.star 0 4 ![1,2,3,9])
                               (.branch 1 9
                                (.star 1 5 ![0,4,7,8,9])
                                (.branch 2 9
                                 (.star 2 5 ![0,5,7,8,9])
                                 (.branch 3 9
                                  (.branch 4 9
                                   (.branch 5 9
                                    (.tri 4 5 9)
                                    (.branch 6 9
                                     (.tri 3 6 9) (.gap 4 ![0,5,6,9])))
                                   (.branch 6 9
                                    (.tri 3 6 9) (.gap 4 ![0,4,6,9])))
                                  (.gap 4 ![1,2,3,9])))))
                              (.branch 3 8
                               (.branch 4 8
                                (.tri 1 4 8)
                                (.branch 6 8
                                 (.tri 3 6 8) (.gap 4 ![0,4,6,8])))
                               (.branch 4 8
                                (.tri 1 4 8) (.gap 4 ![2,3,4,8]))))
                             (.branch 2 8
                              (.perm 0xa9876453120 0xa9876453120)
                              (.branch 3 8
                               (.branch 4 8
                                (.branch 5 8
                                 (.tri 4 5 8)
                                 (.branch 6 8
                                  (.tri 3 6 8) (.gap 4 ![0,5,6,8])))
                                (.branch 6 8
                                 (.tri 3 6 8) (.gap 4 ![0,4,6,8])))
                               (.gap 4 ![1,2,3,8])))))))
                         (.branch 3 7
                          (.branch 4 7
                           (.tri 1 4 7)
                           (.branch 6 7
                            (.tri 3 6 7) (.gap 4 ![0,4,6,7])))
                          (.branch 4 7
                           (.tri 1 4 7) (.gap 4 ![2,3,4,7]))))
                        (.branch 2 7
                         (.perm 0xa9876453120 0xa9876453120)
                         (.branch 3 7
                          (.branch 4 7
                           (.branch 5 7
                            (.tri 4 5 7)
                            (.branch 6 7
                             (.tri 3 6 7) (.gap 4 ![0,5,6,7])))
                           (.branch 6 7
                            (.tri 3 6 7) (.gap 4 ![0,4,6,7])))
                          (.gap 4 ![1,2,3,7])))))))
                    (.branch 4 6
                     (.perm 0xa9875642310 0xa9875642310)
                     (.branch 5 6
                      (.perm 0xa9874651320 0xa9875462130) (.gap 4 ![0,4,5,6]))))
                   (.gap 4 ![1,2,3,6])))))
               (.branch 3 5
                (.perm 0xa9876542310 0xa9876542310) (.gap 4 ![1,2,3,5])))))))
          (.branch 2 3
           (.tri 0 2 3)
           (.branch 2 4
            (.perm 0xa9876543120 0xa9876543120)
            (.branch 3 4
             (.perm 0xa9876542130 0xa9876541320) (.gap 4 ![1,2,3,4]))))))))))
    (.branch 0 4
     (.perm 0xa9876534210 0xa9876534210)
     (.branch 0 5
      (.perm 0xa9876435210 0xa9876354210)
      (.branch 0 6
       (.perm 0xa9875436210 0xa9873654210)
       (.branch 1 2
        (.tri 0 1 2)
        (.branch 1 3
         (.branch 1 4
          (.perm 0xa9876524301 0xa9876532401)
          (.branch 1 5
           (.perm 0xa9876425301 0xa9876352401)
           (.branch 1 6
            (.perm 0xa9875426301 0xa9873652401)
            (.branch 2 3
             (.branch 3 4
              (.perm 0xa9876504213 0xa9876530214)
              (.branch 3 5
               (.perm 0xa9876405213 0xa9876350214)
               (.branch 3 6
                (.perm 0xa9875406213 0xa9873650214)
                (.branch 4 5
                 (.branch 4 6
                  (.branch 5 6
                   (.tri 4 5 6) (.gap 4 ![0,3,5,6]))
                  (.gap 4 ![0,3,4,6]))
                 (.gap 4 ![0,3,4,5])))))
             (.branch 2 4
              (.branch 2 5
               (.perm 0xa9876315402 0xa9876325041)
               (.branch 2 6
                (.perm 0xa9875316402 0xa9873625041)
                (.branch 3 4
                 (.branch 3 5
                  (.perm 0xa9876205413 0xa9876320514)
                  (.branch 3 6
                   (.perm 0xa9875206413 0xa9873620514)
                   (.branch 4 5
                    (.perm 0xa9876105324 0xa9876302154)
                    (.branch 4 6
                     (.perm 0xa9875106324 0xa9873602154)
                     (.branch 5 6
                      (.branch 0 7
                       (.branch 1 7
                        (.tri 0 1 7)
                        (.branch 2 7
                         (.tri 0 2 7)
                         (.branch 5 7
                          (.branch 6 7
                           (.tri 5 6 7) (.gap 4 ![1,2,6,7]))
                          (.gap 4 ![1,2,5,7]))))
                       (.branch 3 7
                        (.perm 0xa9876520413 0xa9876520413)
                        (.branch 5 7
                         (.branch 6 7
                          (.tri 5 6 7) (.gap 4 ![0,3,6,7]))
                         (.gap 4 ![0,3,5,7]))))
                      (.gap 4 ![0,3,5,6]))))))
                 (.branch 3 5
                  (.branch 3 6
                   (.perm 0xa9874206513 0xa9873260514)
                   (.branch 4 5
                    (.branch 4 6
                     (.perm 0xa9873106524 0xa9873206154) (.gap 4 ![0,3,4,6]))
                    (.branch 4 6
                     (.branch 5 6
                      (.branch 0 7
                       (.branch 1 7
                        (.tri 0 1 7)
                        (.branch 2 7
                         (.tri 0 2 7)
                         (.branch 5 7
                          (.branch 6 7
                           (.tri 5 6 7) (.gap 4 ![1,2,6,7]))
                          (.gap 4 ![1,2,5,7]))))
                       (.branch 3 7
                        (.perm 0xa9874260513 0xa9874260513)
                        (.branch 4 7
                         (.perm 0xa9873150624 0xa9872406153) (.gap 4 ![0,3,4,7]))))
                      (.gap 4 ![1,2,5,6]))
                     (.gap 4 ![0,3,4,6]))))
                  (.branch 4 5
                   (.perm 0xa9876534120 0xa9876534120) (.gap 4 ![0,3,4,5]))))))
              (.branch 3 4
               (.perm 0xa9876542301 0xa9876542301)
               (.branch 3 5
                (.perm 0xa9876452301 0xa9876452301)
                (.branch 3 6
                 (.perm 0xa9875462301 0xa9874652301)
                 (.branch 4 5
                  (.branch 4 6
                   (.branch 5 6
                    (.tri 4 5 6) (.gap 4 ![0,3,5,6]))
                   (.gap 4 ![0,3,4,6]))
                  (.gap 4 ![0,3,4,5]))))))))))
         (.branch 1 4
          (.perm 0xa9876534210 0xa9876534210)
          (.branch 1 5
           (.perm 0xa9876435210 0xa9876354210)
           (.branch 1 6
            (.perm 0xa9875436210 0xa9873654210)
            (.branch 2 3
             (.perm 0xa9876543120 0xa9876543120)
             (.branch 2 4
              (.perm 0xa9876534120 0xa9876534120)
              (.branch 2 5
               (.perm 0xa9876435120 0xa9876354120)
               (.branch 2 6
                (.perm 0xa9875436120 0xa9873654120)
                (.branch 3 4
                 (.branch 3 5
                  (.branch 3 6
                   (.perm 0xa9872106543 0xa9873210654) (.gap 4 ![1,2,3,6]))
                  (.gap 4 ![1,2,3,5]))
                 (.gap 4 ![1,2,3,4])))))))))))))))
   (.branch 0 3
    (.perm 0xa9876542310 0xa9876542310)
    (.branch 0 4
     (.perm 0xa9876532410 0xa9876524310)
     (.branch 0 5
      (.perm 0xa9876432510 0xa9876254310)
      (.branch 0 6
       (.perm 0xa9875432610 0xa9872654310)
       (.branch 1 2
        (.perm 0xa9876543201 0xa9876543201)
        (.branch 1 3
         (.perm 0xa9876542301 0xa9876542301)
         (.branch 1 4
          (.perm 0xa9876532401 0xa9876524301)
          (.branch 2 3
           (.branch 2 4
            (.perm 0xa9876510432 0xa9876521043)
            (.branch 2 5
             (.perm 0xa9876410532 0xa9876251043)
             (.branch 2 6
              (.perm 0xa9875410632 0xa9872651043)
              (.branch 4 5
               (.branch 4 6
                (.perm 0xa9873210654 0xa9872106543) (.gap 4 ![0,2,4,6]))
               (.gap 4 ![0,2,4,5])))))
           (.branch 2 4
            (.perm 0xa9876534210 0xa9876534210)
            (.branch 3 4
             (.perm 0xa9876524310 0xa9876532410) (.gap 4 ![0,2,3,4]))))))))))))
  (.branch 0 2
   (.perm 0xa9876543120 0xa9876543120)
   (.branch 0 3
    (.perm 0xa9876542130 0xa9876541320)
    (.branch 1 2
     (.perm 0xa9876543021 0xa9876543102)
     (.branch 1 3
      (.perm 0xa9876542031 0xa9876541302)
      (.branch 2 3
       (.perm 0xa9876541032 0xa9876541032) (.gap 4 ![0,1,2,3])))))))

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
lemma check11 : check (n := 11) (by decide) order11 0 0 cert11 = true := by decide +kernel

def order12 : List (Pair 12) := [
  (0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),
  (1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(0,6),
  (1,6),(2,6),(3,6),(4,6),(5,6),(0,7),(1,7),(2,7),
  (3,7),(4,7),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),
  (4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),
  (4,9),(5,9),(6,9),(7,9),(8,9),(0,10),(1,10),(2,10),
  (3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10),(0,11),
  (1,11),(2,11),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11),
  (9,11),(10,11)]

set_option maxHeartbeats 16000000 in
def cert12 : Tree 12 :=
 (.branch 0 1
  (.branch 0 2
   (.branch 0 3
    (.branch 0 4
     (.star 0 4 ![1,2,3,4])
     (.branch 0 5
      (.star 0 4 ![1,2,3,5])
      (.branch 1 2
       (.tri 0 1 2)
       (.branch 1 3
        (.tri 0 1 3)
        (.branch 1 4
         (.branch 1 5
          (.branch 2 3
           (.tri 0 2 3)
           (.branch 2 4
            (.branch 2 5
             (.branch 1 6
              (.star 1 4 ![0,4,5,6])
              (.branch 2 6
               (.star 2 4 ![0,4,5,6])
               (.branch 3 6
                (.branch 1 7
                 (.star 1 4 ![0,4,5,7])
                 (.branch 2 7
                  (.star 2 4 ![0,4,5,7])
                  (.branch 3 7
                   (.branch 6 7
                    (.tri 3 6 7)
                    (.branch 1 8
                     (.star 1 4 ![0,4,5,8])
                     (.branch 2 8
                      (.star 2 4 ![0,4,5,8])
                      (.branch 3 8
                       (.branch 6 8
                        (.tri 3 6 8)
                        (.branch 7 8
                         (.tri 3 7 8) (.gap 5 ![1,2,6,7,8])))
                       (.gap 4 ![1,2,3,8])))))
                   (.gap 4 ![1,2,3,7]))))
                (.gap 4 ![1,2,3,6]))))
             (.branch 3 4
              (.perm 0xba9876325401 0xba9876325401)
              (.branch 4 5
               (.tri 1 4 5)
               (.branch 0 6
                (.star 0 4 ![1,2,3,6])
                (.branch 1 6
                 (.star 1 4 ![0,4,5,6])
                 (.branch 2 6
                  (.branch 3 6
                   (.branch 4 6
                    (.tri 2 4 6)
                    (.branch 0 7
                     (.star 0 4 ![1,2,3,7])
                     (.branch 1 7
                      (.star 1 4 ![0,4,5,7])
                      (.branch 2 7
                       (.branch 4 7
                        (.tri 2 4 7)
                        (.branch 5 7
                         (.branch 6 7
                          (.tri 2 6 7)
                          (.branch 0 8
                           (.star 0 4 ![1,2,3,8])
                           (.branch 1 8
                            (.star 1 4 ![0,4,5,8])
                            (.branch 2 8
                             (.star 2 5 ![0,4,6,7,8])
                             (.branch 3 8
                              (.branch 4 8
                               (.branch 0 9
                                (.star 0 4 ![1,2,3,9])
                                (.branch 1 9
                                 (.star 1 4 ![0,4,5,9])
                                 (.branch 2 9
                                  (.star 2 5 ![0,4,6,7,9])
                                  (.branch 3 9
                                   (.branch 4 9
                                    (.branch 0 10
                                     (.star 0 4 ![1,2,3,10])
                                     (.branch 1 10
                                      (.star 1 4 ![0,4,5,10])
                                      (.branch 2 10
                                       (.star 2 5 ![0,4,6,7,10])
                                       (.branch 3 10
                                        (.branch 4 10
                                         (.star 4 5 ![1,2,8,9,10])
                                         (.branch 5 10
                                          (.branch 6 10
                                           (.tri 3 6 10)
                                           (.branch 7 10
                                            (.tri 5 7 10) (.gap 5 ![0,4,6,7,10])))
                                          (.gap 4 ![0,4,5,10])))
                                        (.gap 4 ![1,2,3,10])))))
                                    (.branch 5 9
                                     (.branch 6 9
                                      (.tri 3 6 9)
                                      (.branch 7 9
                                       (.tri 5 7 9) (.gap 5 ![0,4,6,7,9])))
                                     (.gap 4 ![0,4,5,9])))
                                   (.gap 4 ![1,2,3,9])))))
                               (.branch 5 8
                                (.branch 6 8
                                 (.tri 3 6 8)
                                 (.branch 7 8
                                  (.tri 5 7 8) (.gap 5 ![0,4,6,7,8])))
                                (.gap 4 ![0,4,5,8])))
                              (.gap 4 ![1,2,3,8]))))))
                         (.gap 4 ![0,4,5,7])))
                       (.branch 3 7
                        (.branch 1 8
                         (.star 1 4 ![0,4,5,8])
                         (.branch 2 8
                          (.perm 0xba9786543210 0xba9786543210)
                          (.branch 3 8
                           (.branch 7 8
                            (.tri 3 7 8)
                            (.branch 1 9
                             (.star 1 4 ![0,4,5,9])
                             (.branch 2 9
                              (.perm 0xba8796543210 0xba7986543210)
                              (.branch 3 9
                               (.branch 7 9
                                (.tri 3 7 9)
                                (.branch 8 9
                                 (.tri 3 8 9) (.gap 5 ![1,2,7,8,9])))
                               (.gap 4 ![1,2,3,9])))))
                           (.gap 4 ![1,2,3,8]))))
                        (.gap 4 ![1,2,3,7]))))))
                   (.branch 4 6
                    (.tri 2 4 6)
                    (.branch 5 6
                     (.branch 0 7
                      (.star 0 4 ![1,2,3,7])
                      (.branch 1 7
                       (.star 1 4 ![0,4,5,7])
                       (.branch 2 7
                        (.branch 4 7
                         (.tri 2 4 7)
                         (.branch 5 7
                          (.branch 6 7
                           (.tri 2 6 7)
                           (.branch 0 8
                            (.star 0 4 ![1,2,3,8])
                            (.branch 4 8
                             (.branch 0 9
                              (.star 0 4 ![1,2,3,9])
                              (.branch 4 9
                               (.branch 0 10
                                (.star 0 4 ![1,2,3,10])
                                (.branch 4 10
                                 (.star 4 5 ![1,2,8,9,10])
                                 (.branch 5 10
                                  (.branch 6 10
                                   (.tri 5 6 10)
                                   (.branch 7 10
                                    (.tri 5 7 10) (.gap 5 ![0,4,6,7,10])))
                                  (.gap 4 ![0,4,5,10]))))
                               (.branch 5 9
                                (.branch 6 9
                                 (.tri 5 6 9)
                                 (.branch 7 9
                                  (.tri 5 7 9) (.gap 5 ![0,4,6,7,9])))
                                (.gap 4 ![0,4,5,9]))))
                             (.branch 5 8
                              (.branch 6 8
                               (.tri 5 6 8)
                               (.branch 7 8
                                (.tri 5 7 8) (.gap 5 ![0,4,6,7,8])))
                              (.gap 4 ![0,4,5,8])))))
                          (.gap 4 ![0,4,5,7])))
                        (.branch 3 7
                         (.branch 4 7
                          (.branch 0 8
                           (.star 0 4 ![1,2,3,8])
                           (.branch 1 8
                            (.star 1 4 ![0,4,5,8])
                            (.branch 2 8
                             (.perm 0xba9786543210 0xba9786543210)
                             (.branch 3 8
                              (.branch 4 8
                               (.perm 0xba9687325401 0xba9768325401)
                               (.branch 5 8
                                (.branch 6 8
                                 (.tri 5 6 8)
                                 (.branch 0 9
                                  (.star 0 4 ![1,2,3,9])
                                  (.branch 1 9
                                   (.star 1 4 ![0,4,5,9])
                                   (.branch 2 9
                                    (.perm 0xba8796543210 0xba7986543210)
                                    (.branch 3 9
                                     (.branch 4 9
                                      (.perm 0xba8697325401 0xba7968325401)
                                      (.branch 5 9
                                       (.branch 6 9
                                        (.tri 5 6 9)
                                        (.branch 8 9
                                         (.tri 3 8 9) (.gap 5 ![0,4,6,8,9])))
                                       (.gap 4 ![0,4,5,9])))
                                     (.gap 4 ![1,2,3,9]))))))
                                (.gap 4 ![0,4,5,8])))
                              (.gap 4 ![1,2,3,8])))))
                          (.branch 5 7
                           (.branch 6 7
                            (.tri 5 6 7)
                            (.branch 0 8
                             (.star 0 4 ![1,2,3,8])
                             (.branch 1 8
                              (.star 1 4 ![0,4,5,8])
                              (.branch 2 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 3 8
                                (.branch 4 8
                                 (.perm 0xba9786543210 0xba9786543210)
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8) (.gap 5 ![0,4,6,7,8])))
                                  (.gap 4 ![0,4,5,8])))
                                (.gap 4 ![1,2,3,8]))))))
                           (.gap 4 ![0,4,5,7])))
                         (.gap 4 ![1,2,3,7])))))
                     (.gap 4 ![0,4,5,6]))))
                  (.branch 3 6
                   (.branch 4 6
                    (.perm 0xba9876325401 0xba9876325401)
                    (.branch 0 7
                     (.star 0 4 ![1,2,3,7])
                     (.branch 1 7
                      (.star 1 4 ![0,4,5,7])
                      (.branch 2 7
                       (.perm 0xba9867543210 0xba9867543210)
                       (.branch 3 7
                        (.branch 4 7
                         (.perm 0xba9867325401 0xba9867325401)
                         (.branch 6 7
                          (.tri 3 6 7)
                          (.branch 0 8
                           (.star 0 4 ![1,2,3,8])
                           (.branch 1 8
                            (.star 1 4 ![0,4,5,8])
                            (.branch 2 8
                             (.perm 0xba9768543210 0xba9687543210)
                             (.branch 3 8
                              (.branch 4 8
                               (.perm 0xba9768325401 0xba9687325401)
                               (.branch 6 8
                                (.tri 3 6 8)
                                (.branch 7 8
                                 (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                              (.gap 4 ![1,2,3,8])))))))
                        (.gap 4 ![1,2,3,7]))))))
                   (.gap 4 ![1,2,3,6]))))))))
            (.branch 2 5
             (.perm 0xba9876453210 0xba9876453210)
             (.branch 3 4
              (.perm 0xba9876542310 0xba9876542310)
              (.branch 3 5
               (.perm 0xba9876452310 0xba9876452310)
               (.branch 4 5
                (.tri 1 4 5) (.gap 4 ![2,3,4,5])))))))
          (.branch 2 3
           (.tri 0 2 3)
           (.branch 2 4
            (.branch 2 5
             (.perm 0xba9876543120 0xba9876543120)
             (.branch 3 5
              (.branch 1 6
               (.branch 0 7
                (.star 0 4 ![1,2,3,7])
                (.branch 1 7
                 (.branch 1 8
                  (.star 1 5 ![0,4,6,7,8])
                  (.branch 2 8
                   (.branch 1 9
                    (.star 1 5 ![0,4,6,7,9])
                    (.branch 2 9
                     (.branch 1 10
                      (.star 1 5 ![0,4,6,7,10])
                      (.branch 2 10
                       (.star 2 5 ![0,4,8,9,10])
                       (.branch 3 10
                        (.branch 5 10
                         (.tri 3 5 10) (.gap 4 ![1,2,5,10]))
                        (.gap 4 ![1,2,3,10]))))
                     (.branch 3 9
                      (.branch 5 9
                       (.tri 3 5 9) (.gap 4 ![1,2,5,9]))
                      (.gap 4 ![1,2,3,9]))))
                   (.branch 3 8
                    (.branch 5 8
                     (.tri 3 5 8) (.gap 4 ![1,2,5,8]))
                    (.gap 4 ![1,2,3,8]))))
                 (.branch 2 7
                  (.branch 1 8
                   (.perm 0xba9786543210 0xba9786543210)
                   (.branch 2 8
                    (.branch 1 9
                     (.perm 0xba8796543210 0xba7986543210)
                     (.branch 2 9
                      (.star 2 5 ![0,4,7,8,9])
                      (.branch 3 9
                       (.branch 5 9
                        (.tri 3 5 9) (.gap 4 ![1,2,5,9]))
                       (.gap 4 ![1,2,3,9]))))
                    (.branch 3 8
                     (.branch 5 8
                      (.tri 3 5 8) (.gap 4 ![1,2,5,8]))
                     (.gap 4 ![1,2,3,8]))))
                  (.branch 3 7
                   (.branch 5 7
                    (.tri 3 5 7) (.gap 4 ![1,2,5,7]))
                   (.gap 4 ![1,2,3,7])))))
               (.branch 2 6
                (.perm 0xba9876543120 0xba9876543120)
                (.branch 3 6
                 (.branch 5 6
                  (.tri 3 5 6) (.gap 4 ![1,2,5,6]))
                 (.gap 4 ![1,2,3,6]))))
              (.gap 4 ![1,2,3,5])))
            (.branch 2 5
             (.branch 3 4
              (.perm 0xba9876542310 0xba9876542310)
              (.branch 3 5
               (.perm 0xba9876451320 0xba9876452130)
               (.branch 4 5
                (.branch 0 6
                 (.star 0 4 ![1,2,3,6])
                 (.branch 1 6
                  (.branch 2 6
                   (.branch 4 6
                    (.tri 1 4 6)
                    (.branch 5 6
                     (.tri 2 5 6)
                     (.branch 0 7
                      (.star 0 4 ![1,2,3,7])
                      (.branch 1 7
                       (.branch 2 7
                        (.branch 1 8
                         (.star 1 5 ![0,4,6,7,8])
                         (.branch 2 8
                          (.star 2 5 ![0,5,6,7,8])
                          (.branch 3 8
                           (.branch 1 9
                            (.star 1 5 ![0,4,6,7,9])
                            (.branch 2 9
                             (.star 2 5 ![0,5,6,7,9])
                             (.branch 3 9
                              (.branch 8 9
                               (.tri 3 8 9)
                               (.branch 1 10
                                (.star 1 5 ![0,4,6,7,10])
                                (.branch 2 10
                                 (.star 2 5 ![0,5,6,7,10])
                                 (.branch 3 10
                                  (.branch 8 10
                                   (.tri 3 8 10)
                                   (.branch 9 10
                                    (.tri 3 9 10) (.gap 5 ![1,2,8,9,10])))
                                  (.gap 4 ![1,2,3,10])))))
                              (.gap 4 ![1,2,3,9]))))
                           (.gap 4 ![1,2,3,8]))))
                        (.branch 3 7
                         (.branch 4 7
                          (.tri 1 4 7)
                          (.branch 5 7
                           (.branch 6 7
                            (.tri 1 6 7)
                            (.branch 0 8
                             (.star 0 4 ![1,2,3,8])
                             (.branch 1 8
                              (.star 1 5 ![0,4,6,7,8])
                              (.branch 2 8
                               (.branch 3 8
                                (.branch 4 8
                                 (.branch 5 8
                                  (.tri 2 5 8)
                                  (.branch 6 8
                                   (.tri 2 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 0 9
                                     (.star 0 4 ![1,2,3,9])
                                     (.branch 1 9
                                      (.star 1 5 ![0,4,6,7,9])
                                      (.branch 2 9
                                       (.star 2 5 ![0,5,6,8,9])
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.branch 5 9
                                          (.tri 4 5 9)
                                          (.branch 7 9
                                           (.tri 3 7 9)
                                           (.branch 8 9
                                            (.tri 3 8 9) (.hit ![8,15,10,9,14,11,13,12,0,1]))))
                                         (.branch 5 9
                                          (.perm 0xba9786453120 0xba9786453120)
                                          (.branch 7 9
                                           (.tri 3 7 9)
                                           (.branch 8 9
                                            (.tri 3 8 9) (.hit ![8,15,10,9,14,11,13,12,0,1])))))
                                        (.gap 4 ![1,2,3,9]))))))))
                                 (.branch 6 8
                                  (.tri 2 6 8)
                                  (.branch 7 8
                                   (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                (.branch 5 8
                                 (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                               (.branch 3 8
                                (.branch 4 8
                                 (.branch 5 8
                                  (.tri 4 5 8)
                                  (.branch 6 8
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 0 9
                                     (.star 0 4 ![1,2,3,9])
                                     (.branch 1 9
                                      (.star 1 5 ![0,4,6,7,9])
                                      (.branch 2 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.branch 5 9
                                          (.tri 4 5 9)
                                          (.branch 6 9
                                           (.branch 0 10
                                            (.star 0 4 ![1,2,3,10])
                                            (.branch 1 10
                                             (.star 1 5 ![0,4,6,7,10])
                                             (.branch 2 10
                                              (.perm 0xb98a76543210 0xb8a976543210)
                                              (.branch 3 10
                                               (.branch 4 10
                                                (.star 4 5 ![1,5,8,9,10])
                                                (.branch 6 10
                                                 (.star 6 5 ![1,2,8,9,10])
                                                 (.branch 7 10
                                                  (.tri 3 7 10) (.gap 5 ![0,4,6,7,10]))))
                                               (.gap 4 ![1,2,3,10])))))
                                           (.branch 7 9
                                            (.tri 3 7 9)
                                            (.branch 8 9
                                             (.tri 3 8 9) (.hit ![8,14,10,9,15,11,13,12,0,1])))))
                                         (.branch 6 9
                                          (.branch 0 10
                                           (.star 0 4 ![1,2,3,10])
                                           (.branch 1 10
                                            (.star 1 5 ![0,4,6,7,10])
                                            (.branch 2 10
                                             (.perm 0xb98a76543210 0xb8a976543210)
                                             (.branch 3 10
                                              (.branch 4 10
                                               (.perm 0xb9a876543210 0xb9a876543210)
                                               (.branch 6 10
                                                (.star 6 5 ![1,2,8,9,10])
                                                (.branch 7 10
                                                 (.tri 3 7 10) (.gap 5 ![0,4,6,7,10]))))
                                              (.gap 4 ![1,2,3,10])))))
                                          (.branch 7 9
                                           (.tri 3 7 9) (.gap 5 ![0,4,6,7,9]))))
                                        (.gap 4 ![1,2,3,9]))))))
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 0 9
                                     (.star 0 4 ![1,2,3,9])
                                     (.branch 1 9
                                      (.star 1 5 ![0,4,6,7,9])
                                      (.branch 2 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.branch 5 9
                                          (.tri 4 5 9)
                                          (.branch 6 9
                                           (.perm 0xba8976543210 0xba8976543210)
                                           (.branch 8 9
                                            (.tri 3 8 9) (.gap 5 ![0,5,6,8,9]))))
                                         (.branch 7 9
                                          (.tri 3 7 9)
                                          (.branch 8 9
                                           (.tri 3 8 9) (.hit ![10,15,8,11,13,9,14,12,0,1]))))
                                        (.gap 4 ![1,2,3,9]))))))))
                                 (.branch 7 8
                                  (.tri 3 7 8)
                                  (.branch 0 9
                                   (.star 0 4 ![1,2,3,9])
                                   (.branch 1 9
                                    (.star 1 5 ![0,4,6,7,9])
                                    (.branch 2 9
                                     (.perm 0xba8976543210 0xba8976543210)
                                     (.branch 3 9
                                      (.branch 4 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 7 9
                                        (.tri 3 7 9)
                                        (.branch 8 9
                                         (.tri 3 8 9) (.gap 5 ![0,4,7,8,9]))))
                                      (.gap 4 ![1,2,3,9])))))))
                                (.gap 4 ![1,2,3,8]))))))
                           (.branch 6 7
                            (.tri 1 6 7)
                            (.branch 0 8
                             (.star 0 4 ![1,2,3,8])
                             (.branch 1 8
                              (.star 1 5 ![0,4,6,7,8])
                              (.branch 2 8
                               (.branch 3 8
                                (.branch 4 8
                                 (.perm 0xba9786453120 0xba9786453120)
                                 (.branch 6 8
                                  (.tri 2 6 8)
                                  (.branch 7 8
                                   (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                (.branch 5 8
                                 (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                               (.branch 3 8
                                (.branch 4 8
                                 (.branch 5 8
                                  (.tri 4 5 8)
                                  (.branch 6 8
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 0 9
                                     (.star 0 4 ![1,2,3,9])
                                     (.branch 1 9
                                      (.star 1 5 ![0,4,6,7,9])
                                      (.branch 2 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.branch 5 9
                                          (.tri 4 5 9)
                                          (.branch 7 9
                                           (.tri 3 7 9)
                                           (.branch 8 9
                                            (.tri 3 8 9) (.gap 5 ![0,5,7,8,9]))))
                                         (.branch 6 9
                                          (.branch 7 9
                                           (.tri 3 7 9)
                                           (.branch 0 10
                                            (.star 0 4 ![1,2,3,10])
                                            (.branch 1 10
                                             (.star 1 5 ![0,4,6,7,10])
                                             (.branch 2 10
                                              (.perm 0xb98a76543210 0xb8a976543210)
                                              (.branch 3 10
                                               (.branch 4 10
                                                (.perm 0xb9a876543210 0xb9a876543210)
                                                (.branch 6 10
                                                 (.star 6 5 ![1,2,8,9,10]) (.hit ![10,15,16,11,8,9,13,12,0,1])))
                                               (.gap 4 ![1,2,3,10]))))))
                                          (.branch 7 9
                                           (.tri 3 7 9) (.gap 5 ![0,4,6,7,9]))))
                                        (.gap 4 ![1,2,3,9]))))))
                                   (.branch 7 8
                                    (.tri 3 7 8) (.gap 5 ![0,5,6,7,8]))))
                                 (.branch 7 8
                                  (.tri 3 7 8)
                                  (.branch 0 9
                                   (.star 0 4 ![1,2,3,9])
                                   (.branch 1 9
                                    (.star 1 5 ![0,4,6,7,9])
                                    (.branch 2 9
                                     (.perm 0xba8976543210 0xba8976543210)
                                     (.branch 3 9
                                      (.branch 4 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 7 9
                                        (.tri 3 7 9)
                                        (.branch 8 9
                                         (.tri 3 8 9) (.gap 5 ![0,4,7,8,9]))))
                                      (.gap 4 ![1,2,3,9])))))))
                                (.gap 4 ![1,2,3,8]))))))))
                         (.branch 4 7
                          (.tri 1 4 7) (.gap 4 ![2,3,4,7]))))
                       (.branch 2 7
                        (.perm 0xba9876453120 0xba9876453120)
                        (.branch 3 7
                         (.branch 1 8
                          (.perm 0xba9786543210 0xba9786543210)
                          (.branch 2 8
                           (.perm 0xba9786453120 0xba9786453120)
                           (.branch 3 8
                            (.branch 7 8
                             (.tri 3 7 8)
                             (.branch 1 9
                              (.perm 0xba8796543210 0xba7986543210)
                              (.branch 2 9
                               (.perm 0xba8796453120 0xba7986453120)
                               (.branch 3 9
                                (.branch 7 9
                                 (.tri 3 7 9)
                                 (.branch 8 9
                                  (.tri 3 8 9) (.gap 5 ![1,2,7,8,9])))
                                (.gap 4 ![1,2,3,9])))))
                            (.gap 4 ![1,2,3,8]))))
                         (.gap 4 ![1,2,3,7])))))))
                   (.branch 3 6
                    (.branch 4 6
                     (.tri 1 4 6)
                     (.branch 5 6
                      (.branch 0 7
                       (.star 0 4 ![1,2,3,7])
                       (.branch 1 7
                        (.branch 2 7
                         (.perm 0xba9867543210 0xba9867543210)
                         (.branch 3 7
                          (.branch 0 8
                           (.star 0 4 ![1,2,3,8])
                           (.branch 1 8
                            (.star 1 5 ![0,4,6,7,8])
                            (.branch 2 8
                             (.branch 3 8
                              (.branch 0 9
                               (.star 0 4 ![1,2,3,9])
                               (.branch 1 9
                                (.star 1 5 ![0,4,6,7,9])
                                (.branch 2 9
                                 (.branch 3 9
                                  (.branch 1 10
                                   (.star 1 5 ![0,4,6,7,10])
                                   (.branch 2 10
                                    (.star 2 5 ![0,5,8,9,10])
                                    (.branch 3 10
                                     (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                  (.branch 5 9
                                   (.tri 2 5 9) (.gap 4 ![1,3,5,9])))
                                 (.branch 3 9
                                  (.branch 1 10
                                   (.star 1 5 ![0,4,6,7,10])
                                   (.branch 2 10
                                    (.perm 0xb9a876543210 0xb9a876543210)
                                    (.branch 3 10
                                     (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                  (.gap 4 ![1,2,3,9])))))
                              (.branch 5 8
                               (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                             (.branch 3 8
                              (.branch 1 9
                               (.star 1 5 ![0,4,6,7,9])
                               (.branch 2 9
                                (.perm 0xba8976543210 0xba8976543210)
                                (.branch 3 9
                                 (.branch 1 10
                                  (.star 1 5 ![0,4,6,7,10])
                                  (.branch 2 10
                                   (.perm 0xb98a76543210 0xb8a976543210)
                                   (.branch 3 10
                                    (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                 (.gap 4 ![1,2,3,9]))))
                              (.gap 4 ![1,2,3,8])))))
                          (.branch 4 7
                           (.tri 1 4 7) (.gap 4 ![2,3,4,7]))))
                        (.branch 2 7
                         (.branch 3 7
                          (.branch 4 7
                           (.branch 1 8
                            (.perm 0xba9786543210 0xba9786543210)
                            (.branch 2 8
                             (.perm 0xba9687453120 0xba9768453120)
                             (.branch 3 8
                              (.branch 1 9
                               (.perm 0xba8796543210 0xba7986543210)
                               (.branch 2 9
                                (.perm 0xba8697453120 0xba7968453120)
                                (.branch 3 9
                                 (.branch 1 10
                                  (.perm 0xb987a6543210 0xb7a986543210)
                                  (.branch 2 10
                                   (.perm 0xb986a7453120 0xb7a968453120)
                                   (.branch 3 10
                                    (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                 (.gap 4 ![1,2,3,9]))))
                              (.gap 4 ![1,2,3,8]))))
                           (.branch 5 7
                            (.tri 2 5 7)
                            (.branch 6 7
                             (.tri 3 6 7)
                             (.branch 0 8
                              (.star 0 4 ![1,2,3,8])
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.branch 3 8
                                 (.branch 4 8
                                  (.perm 0xba9678453120 0xba9678453120)
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 2 7 8) (.gap 5 ![0,4,6,7,8]))))
                                 (.branch 5 8
                                  (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                                (.branch 3 8
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.tri 4 5 8)
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 0 9
                                     (.star 0 4 ![1,2,3,9])
                                     (.branch 1 9
                                      (.perm 0xba8796543210 0xba7986543210)
                                      (.branch 2 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.branch 5 9
                                          (.tri 4 5 9)
                                          (.branch 7 9
                                           (.tri 3 7 9)
                                           (.branch 8 9
                                            (.tri 3 8 9) (.gap 5 ![0,5,7,8,9]))))
                                         (.branch 6 9
                                          (.tri 3 6 9)
                                          (.branch 7 9
                                           (.tri 3 7 9) (.gap 5 ![0,4,6,7,9]))))
                                        (.gap 4 ![1,2,3,9])))))))
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                 (.gap 4 ![1,2,3,8]))))))))
                          (.branch 5 7
                           (.tri 2 5 7) (.gap 4 ![1,3,5,7])))
                         (.branch 3 7
                          (.branch 4 7
                           (.branch 5 7
                            (.tri 4 5 7)
                            (.branch 6 7
                             (.tri 3 6 7)
                             (.branch 0 8
                              (.star 0 4 ![1,2,3,8])
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.perm 0xba9786543210 0xba9786543210)
                                (.branch 3 8
                                 (.branch 4 8
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 1 9
                                     (.perm 0xba8796543210 0xba7986543210)
                                     (.branch 2 9
                                      (.perm 0xba8796543210 0xba7986543210)
                                      (.branch 3 9
                                       (.branch 4 9
                                        (.star 4 5 ![1,5,7,8,9])
                                        (.branch 6 9
                                         (.tri 3 6 9)
                                         (.branch 7 9
                                          (.tri 3 7 9) (.hit ![8,14,2,9,13,3,12,15,4,5]))))
                                       (.gap 4 ![1,2,3,9]))))))
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8)
                                     (.branch 0 9
                                      (.star 0 4 ![1,2,3,9])
                                      (.branch 1 9
                                       (.perm 0xba8796543210 0xba7986543210)
                                       (.branch 2 9
                                        (.perm 0xba8796543210 0xba7986543210)
                                        (.branch 3 9
                                         (.branch 4 9
                                          (.perm 0xba8976543210 0xba8976543210)
                                          (.branch 5 9
                                           (.star 5 5 ![2,4,6,8,9])
                                           (.branch 6 9
                                            (.tri 3 6 9)
                                            (.branch 7 9
                                             (.tri 3 7 9) (.hit ![10,14,8,11,12,9,13,15,0,1])))))
                                         (.gap 4 ![1,2,3,9])))))))
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8)
                                     (.branch 0 9
                                      (.star 0 4 ![1,2,3,9])
                                      (.branch 1 9
                                       (.perm 0xba8796543210 0xba7986543210)
                                       (.branch 2 9
                                        (.perm 0xba8796543210 0xba7986543210)
                                        (.branch 3 9
                                         (.branch 5 9
                                          (.perm 0xba8976543210 0xba8976543210)
                                          (.branch 6 9
                                           (.tri 3 6 9)
                                           (.branch 7 9
                                            (.tri 3 7 9) (.hit ![8,15,10,9,13,11,12,14,0,1]))))
                                         (.gap 4 ![1,2,3,9])))))))))
                                 (.gap 4 ![1,2,3,8])))))))
                           (.branch 6 7
                            (.tri 3 6 7)
                            (.branch 0 8
                             (.star 0 4 ![1,2,3,8])
                             (.branch 1 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 2 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 3 8
                                (.branch 4 8
                                 (.perm 0xba9786543210 0xba9786543210)
                                 (.branch 6 8
                                  (.tri 3 6 8)
                                  (.branch 7 8
                                   (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                (.gap 4 ![1,2,3,8])))))))
                          (.gap 4 ![1,2,3,7])))))
                      (.branch 0 7
                       (.star 0 4 ![1,2,3,7])
                       (.branch 1 7
                        (.branch 2 7
                         (.perm 0xba9867543210 0xba9867543210)
                         (.branch 3 7
                          (.branch 4 7
                           (.tri 1 4 7)
                           (.branch 5 7
                            (.perm 0xba9867543210 0xba9867543210)
                            (.branch 6 7
                             (.tri 1 6 7)
                             (.branch 0 8
                              (.star 0 4 ![1,2,3,8])
                              (.branch 1 8
                               (.star 1 5 ![0,4,6,7,8])
                               (.branch 2 8
                                (.branch 3 8
                                 (.branch 4 8
                                  (.perm 0xba9768453120 0xba9687453120)
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                 (.branch 5 8
                                  (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                                (.branch 3 8
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.tri 4 5 8)
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8) (.gap 5 ![0,5,6,7,8]))))
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                 (.gap 4 ![1,2,3,8]))))))))
                          (.branch 4 7
                           (.tri 1 4 7) (.gap 4 ![2,3,4,7]))))
                        (.branch 2 7
                         (.branch 3 7
                          (.branch 4 7
                           (.perm 0xba9867453120 0xba9867453120)
                           (.branch 5 7
                            (.tri 2 5 7)
                            (.branch 6 7
                             (.tri 3 6 7)
                             (.branch 0 8
                              (.star 0 4 ![1,2,3,8])
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.perm 0xba9687453120 0xba9768453120)
                                (.branch 3 8
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.tri 4 5 8)
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8) (.gap 5 ![0,5,6,7,8]))))
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                 (.gap 4 ![1,2,3,8]))))))))
                          (.branch 5 7
                           (.tri 2 5 7) (.gap 4 ![1,3,5,7])))
                         (.branch 3 7
                          (.branch 4 7
                           (.branch 5 7
                            (.tri 4 5 7)
                            (.branch 6 7
                             (.tri 3 6 7)
                             (.branch 0 8
                              (.star 0 4 ![1,2,3,8])
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.perm 0xba9786543210 0xba9786543210)
                                (.branch 3 8
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.tri 4 5 8)
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 3 7 8) (.gap 5 ![0,5,6,7,8]))))
                                  (.branch 6 8
                                   (.tri 3 6 8)
                                   (.branch 7 8
                                    (.tri 3 7 8)
                                    (.branch 1 9
                                     (.perm 0xba8796543210 0xba7986543210)
                                     (.branch 2 9
                                      (.perm 0xba8796543210 0xba7986543210)
                                      (.branch 3 9
                                       (.branch 6 9
                                        (.tri 3 6 9)
                                        (.branch 7 9
                                         (.tri 3 7 9) (.hit ![8,15,2,9,13,3,12,14,4,5])))
                                       (.gap 4 ![1,2,3,9])))))))
                                 (.gap 4 ![1,2,3,8])))))))
                           (.branch 6 7
                            (.tri 3 6 7)
                            (.branch 0 8
                             (.star 0 4 ![1,2,3,8])
                             (.branch 1 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 2 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 3 8
                                (.branch 4 8
                                 (.perm 0xba9786543210 0xba9786543210)
                                 (.branch 6 8
                                  (.tri 3 6 8)
                                  (.branch 7 8
                                   (.tri 3 7 8) (.gap 5 ![0,4,6,7,8]))))
                                (.gap 4 ![1,2,3,8])))))))
                          (.gap 4 ![1,2,3,7])))))))
                    (.branch 4 6
                     (.tri 1 4 6) (.gap 4 ![2,3,4,6]))))
                  (.branch 2 6
                   (.perm 0xba9876453120 0xba9876453120)
                   (.branch 3 6
                    (.branch 1 7
                     (.perm 0xba9867543210 0xba9867543210)
                     (.branch 2 7
                      (.perm 0xba9867453120 0xba9867453120)
                      (.branch 3 7
                       (.branch 6 7
                        (.tri 3 6 7)
                        (.branch 1 8
                         (.perm 0xba9768543210 0xba9687543210)
                         (.branch 2 8
                          (.perm 0xba9768453120 0xba9687453120)
                          (.branch 3 8
                           (.branch 6 8
                            (.tri 3 6 8)
                            (.branch 7 8
                             (.tri 3 7 8) (.gap 5 ![1,2,6,7,8])))
                           (.gap 4 ![1,2,3,8])))))
                       (.gap 4 ![1,2,3,7]))))
                    (.gap 4 ![1,2,3,6])))))
                (.branch 0 6
                 (.star 0 4 ![1,2,3,6])
                 (.branch 1 6
                  (.branch 2 6
                   (.branch 4 6
                    (.tri 1 4 6)
                    (.branch 5 6
                     (.tri 2 5 6) (.gap 4 ![0,4,5,6])))
                   (.branch 3 6
                    (.branch 4 6
                     (.tri 1 4 6)
                     (.branch 0 7
                      (.star 0 4 ![1,2,3,7])
                      (.branch 1 7
                       (.branch 2 7
                        (.perm 0xba9867543210 0xba9867543210)
                        (.branch 3 7
                         (.branch 0 8
                          (.star 0 4 ![1,2,3,8])
                          (.branch 1 8
                           (.star 1 5 ![0,4,6,7,8])
                           (.branch 2 8
                            (.branch 3 8
                             (.branch 0 9
                              (.star 0 4 ![1,2,3,9])
                              (.branch 1 9
                               (.star 1 5 ![0,4,6,7,9])
                               (.branch 2 9
                                (.branch 3 9
                                 (.branch 1 10
                                  (.star 1 5 ![0,4,6,7,10])
                                  (.branch 2 10
                                   (.star 2 5 ![0,5,8,9,10])
                                   (.branch 3 10
                                    (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                 (.branch 5 9
                                  (.tri 2 5 9) (.gap 4 ![1,3,5,9])))
                                (.branch 3 9
                                 (.branch 1 10
                                  (.star 1 5 ![0,4,6,7,10])
                                  (.branch 2 10
                                   (.perm 0xb9a876543210 0xb9a876543210)
                                   (.branch 3 10
                                    (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                 (.gap 4 ![1,2,3,9])))))
                             (.branch 5 8
                              (.tri 2 5 8) (.gap 4 ![1,3,5,8])))
                            (.branch 3 8
                             (.branch 1 9
                              (.star 1 5 ![0,4,6,7,9])
                              (.branch 2 9
                               (.perm 0xba8976543210 0xba8976543210)
                               (.branch 3 9
                                (.branch 1 10
                                 (.star 1 5 ![0,4,6,7,10])
                                 (.branch 2 10
                                  (.perm 0xb98a76543210 0xb8a976543210)
                                  (.branch 3 10
                                   (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                (.gap 4 ![1,2,3,9]))))
                             (.gap 4 ![1,2,3,8])))))
                         (.branch 4 7
                          (.tri 1 4 7) (.gap 4 ![2,3,4,7]))))
                       (.branch 2 7
                        (.branch 3 7
                         (.branch 4 7
                          (.branch 1 8
                           (.perm 0xba9786543210 0xba9786543210)
                           (.branch 2 8
                            (.perm 0xba9687453120 0xba9768453120)
                            (.branch 3 8
                             (.branch 1 9
                              (.perm 0xba8796543210 0xba7986543210)
                              (.branch 2 9
                               (.perm 0xba8697453120 0xba7968453120)
                               (.branch 3 9
                                (.branch 1 10
                                 (.perm 0xb987a6543210 0xb7a986543210)
                                 (.branch 2 10
                                  (.perm 0xb986a7453120 0xb7a968453120)
                                  (.branch 3 10
                                   (.star 3 6 ![0,6,7,8,9,10]) (.gap 4 ![1,2,3,10]))))
                                (.gap 4 ![1,2,3,9]))))
                             (.gap 4 ![1,2,3,8]))))
                          (.branch 5 7
                           (.tri 2 5 7) (.gap 4 ![0,4,5,7])))
                         (.branch 5 7
                          (.tri 2 5 7) (.gap 4 ![1,3,5,7])))
                        (.branch 3 7
                         (.branch 1 8
                          (.perm 0xba9786543210 0xba9786543210)
                          (.branch 2 8
                           (.perm 0xba9786543210 0xba9786543210)
                           (.branch 3 8
                            (.branch 7 8
                             (.tri 3 7 8)
                             (.branch 1 9
                              (.perm 0xba8796543210 0xba7986543210)
                              (.branch 2 9
                               (.perm 0xba8796543210 0xba7986543210)
                               (.branch 3 9
                                (.branch 7 9
                                 (.tri 3 7 9)
                                 (.branch 8 9
                                  (.tri 3 8 9) (.gap 5 ![1,2,7,8,9])))
                                (.gap 4 ![1,2,3,9])))))
                            (.gap 4 ![1,2,3,8]))))
                         (.gap 4 ![1,2,3,7]))))))
                    (.branch 4 6
                     (.tri 1 4 6) (.gap 4 ![2,3,4,6]))))
                  (.branch 2 6
                   (.perm 0xba9876453120 0xba9876453120)
                   (.branch 3 6
                    (.branch 1 7
                     (.perm 0xba9867543210 0xba9867543210)
                     (.branch 2 7
                      (.perm 0xba9867453120 0xba9867453120)
                      (.branch 3 7
                       (.branch 6 7
                        (.tri 3 6 7)
                        (.branch 1 8
                         (.perm 0xba9768543210 0xba9687543210)
                         (.branch 2 8
                          (.perm 0xba9768453120 0xba9687453120)
                          (.branch 3 8
                           (.branch 6 8
                            (.tri 3 6 8)
                            (.branch 7 8
                             (.tri 3 7 8) (.gap 5 ![1,2,6,7,8])))
                           (.gap 4 ![1,2,3,8])))))
                       (.gap 4 ![1,2,3,7]))))
                    (.gap 4 ![1,2,3,6]))))))))
             (.branch 3 5
              (.perm 0xba9876542310 0xba9876542310) (.gap 4 ![1,2,3,5]))))))
         (.branch 2 3
          (.tri 0 2 3)
          (.branch 2 4
           (.perm 0xba9876543120 0xba9876543120)
           (.branch 3 4
            (.perm 0xba9876542130 0xba9876541320) (.gap 4 ![1,2,3,4])))))))))
    (.branch 0 4
     (.perm 0xba9876534210 0xba9876534210)
     (.branch 0 5
      (.perm 0xba9876435210 0xba9876354210)
      (.branch 1 2
       (.tri 0 1 2)
       (.branch 1 3
        (.branch 1 4
         (.perm 0xba9876524301 0xba9876532401)
         (.branch 1 5
          (.perm 0xba9876425301 0xba9876352401)
          (.branch 2 3
           (.branch 2 4
            (.perm 0xba9876514302 0xba9876532041)
            (.branch 2 5
             (.perm 0xba9876415302 0xba9876352041)
             (.branch 3 4
              (.perm 0xba9876504213 0xba9876530214)
              (.branch 3 5
               (.perm 0xba9876405213 0xba9876350214)
               (.branch 4 5
                (.branch 0 6
                 (.branch 1 6
                  (.tri 0 1 6)
                  (.branch 2 6
                   (.tri 0 2 6)
                   (.branch 4 6
                    (.branch 5 6
                     (.tri 4 5 6) (.gap 4 ![1,2,5,6]))
                    (.gap 4 ![1,2,4,6]))))
                 (.branch 3 6
                  (.perm 0xba9876540213 0xba9876540213)
                  (.branch 4 6
                   (.branch 5 6
                    (.tri 4 5 6) (.gap 4 ![0,3,5,6]))
                   (.gap 4 ![0,3,4,6]))))
                (.gap 4 ![0,3,4,5]))))))
           (.branch 2 4
            (.branch 2 5
             (.perm 0xba9876315402 0xba9876325041)
             (.branch 3 4
              (.branch 3 5
               (.perm 0xba9876205413 0xba9876320514)
               (.branch 4 5
                (.perm 0xba9876105324 0xba9876302154)
                (.branch 0 6
                 (.branch 1 6
                  (.tri 0 1 6)
                  (.branch 2 6
                   (.tri 0 2 6)
                   (.branch 3 6
                    (.branch 4 6
                     (.tri 3 4 6)
                     (.branch 5 6
                      (.branch 0 7
                       (.branch 1 7
                        (.tri 0 1 7)
                        (.branch 2 7
                         (.tri 0 2 7)
                         (.branch 3 7
                          (.branch 4 7
                           (.tri 3 4 7)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 0 6 7)
                             (.branch 0 8
                              (.star 0 5 ![1,2,6,7,8])
                              (.branch 1 8
                               (.branch 0 9
                                (.star 0 5 ![1,2,6,7,9])
                                (.branch 1 9
                                 (.branch 0 10
                                  (.star 0 5 ![1,2,6,7,10])
                                  (.branch 1 10
                                   (.star 1 5 ![0,3,8,9,10])
                                   (.branch 2 10
                                    (.branch 3 10
                                     (.star 3 5 ![1,4,6,7,10])
                                     (.branch 4 10
                                      (.tri 2 4 10)
                                      (.branch 5 10
                                       (.branch 6 10
                                        (.tri 5 6 10)
                                        (.branch 7 10
                                         (.tri 5 7 10) (.gap 5 ![1,4,6,7,10])))
                                       (.gap 4 ![0,3,5,10]))))
                                    (.branch 3 10
                                     (.star 3 5 ![1,4,6,7,10])
                                     (.branch 5 10
                                      (.branch 6 10
                                       (.tri 5 6 10)
                                       (.branch 7 10
                                        (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                      (.gap 4 ![0,3,5,10]))))))
                                 (.branch 2 9
                                  (.branch 3 9
                                   (.star 3 5 ![1,4,6,7,9])
                                   (.branch 4 9
                                    (.tri 2 4 9)
                                    (.branch 5 9
                                     (.branch 6 9
                                      (.tri 5 6 9)
                                      (.branch 7 9
                                       (.tri 5 7 9) (.gap 5 ![1,4,6,7,9])))
                                     (.gap 4 ![0,3,5,9]))))
                                  (.branch 3 9
                                   (.star 3 5 ![1,4,6,7,9])
                                   (.branch 5 9
                                    (.branch 6 9
                                     (.tri 5 6 9)
                                     (.branch 7 9
                                      (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                    (.gap 4 ![0,3,5,9]))))))
                               (.branch 2 8
                                (.branch 3 8
                                 (.star 3 5 ![1,4,6,7,8])
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8) (.gap 5 ![1,4,6,7,8])))
                                   (.gap 4 ![0,3,5,8]))))
                                (.branch 3 8
                                 (.star 3 5 ![1,4,6,7,8])
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                  (.gap 4 ![0,3,5,8])))))))
                            (.gap 4 ![1,2,5,7])))
                          (.branch 4 7
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 0 6 7)
                             (.branch 0 8
                              (.star 0 5 ![1,2,6,7,8])
                              (.branch 1 8
                               (.branch 2 8
                                (.branch 3 8
                                 (.tri 1 3 8)
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8)
                                     (.branch 0 9
                                      (.star 0 5 ![1,2,6,7,9])
                                      (.branch 1 9
                                       (.branch 2 9
                                        (.perm 0xba7698542301 0xba7698542301)
                                        (.branch 3 9
                                         (.tri 1 3 9)
                                         (.branch 4 9
                                          (.branch 5 9
                                           (.branch 6 9
                                            (.tri 5 6 9)
                                            (.branch 7 9
                                             (.tri 4 7 9)
                                             (.branch 8 9
                                              (.tri 1 8 9)
                                              (.branch 0 10
                                               (.star 0 5 ![1,2,6,7,10])
                                               (.branch 1 10
                                                (.star 1 5 ![0,3,8,9,10])
                                                (.branch 2 10
                                                 (.branch 3 10
                                                  (.branch 0 11
                                                   (.star 0 5 ![1,2,6,7,11])
                                                   (.branch 1 11
                                                    (.star 1 5 ![0,3,8,9,11])
                                                    (.branch 2 11
                                                     (.star 2 5 ![0,4,8,10,11])
                                                     (.branch 3 11
                                                      (.star 3 5 ![1,4,6,10,11])
                                                      (.branch 5 11
                                                       (.branch 6 11
                                                        (.tri 5 6 11)
                                                        (.branch 7 11
                                                         (.tri 5 7 11) (.gap 5 ![1,2,6,7,11])))
                                                       (.gap 4 ![0,3,5,11]))))))
                                                  (.branch 5 10
                                                   (.branch 7 10
                                                    (.tri 5 7 10)
                                                    (.branch 8 10
                                                     (.tri 2 8 10) (.hit ![4,16,0,5,14,1,13,15,6,7])))
                                                   (.gap 4 ![0,3,5,10])))
                                                 (.branch 3 10
                                                  (.perm 0xba7698542301 0xba7698542301)
                                                  (.branch 5 10
                                                   (.branch 6 10
                                                    (.tri 5 6 10)
                                                    (.branch 7 10
                                                     (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                                   (.gap 4 ![0,3,5,10])))))))))
                                           (.gap 4 ![0,3,5,9]))
                                          (.branch 5 9
                                           (.branch 7 9
                                            (.tri 5 7 9)
                                            (.branch 8 9
                                             (.tri 1 8 9)
                                             (.branch 0 10
                                              (.star 0 5 ![1,2,6,7,10])
                                              (.branch 1 10
                                               (.star 1 5 ![0,3,8,9,10])
                                               (.branch 2 10
                                                (.branch 3 10
                                                 (.perm 0xb9a867534120 0xb9a867534120)
                                                 (.branch 5 10
                                                  (.branch 7 10
                                                   (.tri 5 7 10)
                                                   (.branch 8 10
                                                    (.tri 2 8 10) (.hit ![4,16,0,5,14,1,13,15,6,7])))
                                                  (.gap 4 ![0,3,5,10])))
                                                (.branch 3 10
                                                 (.branch 4 10
                                                  (.tri 3 4 10)
                                                  (.branch 5 10
                                                   (.branch 6 10
                                                    (.tri 3 6 10)
                                                    (.branch 7 10
                                                     (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                                   (.gap 4 ![0,4,5,10])))
                                                 (.branch 5 10
                                                  (.branch 6 10
                                                   (.tri 5 6 10)
                                                   (.branch 7 10
                                                    (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                                  (.gap 4 ![0,3,5,10]))))))))
                                           (.gap 4 ![0,3,5,9])))))
                                       (.branch 2 9
                                        (.perm 0xba9867534120 0xba9867534120)
                                        (.branch 3 9
                                         (.branch 4 9
                                          (.tri 3 4 9)
                                          (.branch 5 9
                                           (.branch 6 9
                                            (.tri 3 6 9)
                                            (.branch 7 9
                                             (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                           (.gap 4 ![0,4,5,9])))
                                         (.branch 5 9
                                          (.branch 6 9
                                           (.tri 5 6 9)
                                           (.branch 7 9
                                            (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                          (.gap 4 ![0,3,5,9]))))))))
                                   (.gap 4 ![0,3,5,8]))))
                                (.branch 3 8
                                 (.tri 1 3 8)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.branch 7 8
                                    (.tri 4 7 8)
                                    (.branch 0 9
                                     (.star 0 5 ![1,2,6,7,9])
                                     (.branch 1 9
                                      (.branch 2 9
                                       (.perm 0xba8976543210 0xba8976543210)
                                       (.branch 3 9
                                        (.tri 1 3 9)
                                        (.branch 5 9
                                         (.branch 7 9
                                          (.tri 5 7 9)
                                          (.branch 8 9
                                           (.tri 1 8 9) (.gap 5 ![2,3,7,8,9])))
                                         (.gap 4 ![0,3,5,9]))))
                                      (.branch 2 9
                                       (.branch 3 9
                                        (.perm 0xba6987510324 0xba8769502143)
                                        (.branch 5 9
                                         (.branch 8 9
                                          (.tri 5 8 9)
                                          (.branch 0 10
                                           (.star 0 5 ![1,2,6,7,10])
                                           (.branch 1 10
                                            (.perm 0xb9a876543210 0xb9a876543210)
                                            (.branch 2 10
                                             (.branch 3 10
                                              (.perm 0xb96a87510324 0xb8a769502143)
                                              (.branch 5 10
                                               (.branch 8 10
                                                (.tri 5 8 10)
                                                (.branch 9 10
                                                 (.tri 2 9 10) (.gap 5 ![0,3,8,9,10])))
                                               (.gap 4 ![0,3,5,10])))
                                             (.branch 3 10
                                              (.perm 0xb9a678501234 0xb9a678501234)
                                              (.branch 5 10
                                               (.branch 6 10
                                                (.tri 5 6 10)
                                                (.branch 7 10
                                                 (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                               (.gap 4 ![0,3,5,10])))))))
                                         (.gap 4 ![0,3,5,9])))
                                       (.branch 3 9
                                        (.perm 0xba9678501234 0xba9678501234)
                                        (.branch 5 9
                                         (.branch 6 9
                                          (.tri 5 6 9)
                                          (.branch 7 9
                                           (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                         (.gap 4 ![0,3,5,9])))))))
                                   (.gap 4 ![0,3,5,8]))
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8)
                                     (.branch 0 9
                                      (.star 0 5 ![1,2,6,7,9])
                                      (.branch 1 9
                                       (.branch 2 9
                                        (.perm 0xba8976543210 0xba8976543210)
                                        (.branch 3 9
                                         (.tri 1 3 9)
                                         (.branch 5 9
                                          (.branch 7 9
                                           (.tri 5 7 9)
                                           (.branch 8 9
                                            (.tri 1 8 9) (.gap 5 ![2,3,7,8,9])))
                                          (.gap 4 ![0,3,5,9]))))
                                       (.branch 2 9
                                        (.branch 3 9
                                         (.perm 0xba8967534120 0xba8967534120)
                                         (.branch 5 9
                                          (.branch 0 10
                                           (.star 0 5 ![1,2,6,7,10])
                                           (.branch 1 10
                                            (.perm 0xb9a876543210 0xb9a876543210)
                                            (.branch 2 10
                                             (.perm 0xb8a967534120 0xb98a67534120)
                                             (.branch 3 10
                                              (.branch 4 10
                                               (.tri 3 4 10)
                                               (.branch 5 10
                                                (.branch 6 10
                                                 (.tri 3 6 10)
                                                 (.branch 7 10
                                                  (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                                (.gap 4 ![0,4,5,10])))
                                              (.branch 5 10
                                               (.branch 6 10
                                                (.tri 5 6 10)
                                                (.branch 7 10
                                                 (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                               (.gap 4 ![0,3,5,10]))))))
                                          (.gap 4 ![0,3,5,9])))
                                        (.branch 3 9
                                         (.branch 4 9
                                          (.tri 3 4 9)
                                          (.branch 5 9
                                           (.branch 6 9
                                            (.tri 3 6 9)
                                            (.branch 7 9
                                             (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                           (.gap 4 ![0,4,5,9])))
                                         (.branch 5 9
                                          (.branch 6 9
                                           (.tri 5 6 9)
                                           (.branch 7 9
                                            (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                          (.gap 4 ![0,3,5,9]))))))))
                                   (.gap 4 ![0,3,5,8])))))
                               (.branch 2 8
                                (.perm 0xba9867534120 0xba9867534120)
                                (.branch 3 8
                                 (.branch 4 8
                                  (.tri 3 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                   (.gap 4 ![0,4,5,8])))
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                  (.gap 4 ![0,3,5,8])))))))
                            (.gap 4 ![1,2,5,7]))
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 0 6 7)
                             (.branch 0 8
                              (.star 0 5 ![1,2,6,7,8])
                              (.branch 1 8
                               (.branch 2 8
                                (.branch 3 8
                                 (.tri 1 3 8)
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 7 8
                                    (.tri 5 7 8)
                                    (.branch 0 9
                                     (.star 0 5 ![1,2,6,7,9])
                                     (.branch 1 9
                                      (.branch 2 9
                                       (.perm 0xba7698542301 0xba7698542301)
                                       (.branch 3 9
                                        (.tri 1 3 9)
                                        (.branch 4 9
                                         (.perm 0xba7698542301 0xba7698542301)
                                         (.branch 5 9
                                          (.branch 6 9
                                           (.tri 5 6 9)
                                           (.branch 8 9
                                            (.tri 1 8 9)
                                            (.branch 0 10
                                             (.star 0 5 ![1,2,6,7,10])
                                             (.branch 1 10
                                              (.star 1 5 ![0,3,8,9,10])
                                              (.branch 2 10
                                               (.branch 3 10
                                                (.perm 0xb976a8531402 0xb7a698524031)
                                                (.branch 4 10
                                                 (.tri 2 4 10)
                                                 (.branch 5 10
                                                  (.branch 6 10
                                                   (.tri 5 6 10)
                                                   (.branch 7 10
                                                    (.tri 5 7 10) (.gap 5 ![1,4,6,7,10])))
                                                  (.gap 4 ![0,3,5,10]))))
                                               (.branch 3 10
                                                (.perm 0xba7698542301 0xba7698542301)
                                                (.branch 5 10
                                                 (.branch 6 10
                                                  (.tri 5 6 10)
                                                  (.branch 7 10
                                                   (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                                 (.gap 4 ![0,3,5,10]))))))))
                                          (.gap 4 ![0,3,5,9])))))
                                      (.branch 2 9
                                       (.branch 3 9
                                        (.perm 0xba7698531402 0xba7698524031)
                                        (.branch 4 9
                                         (.tri 2 4 9)
                                         (.branch 5 9
                                          (.branch 6 9
                                           (.tri 5 6 9)
                                           (.branch 7 9
                                            (.tri 5 7 9) (.gap 5 ![1,4,6,7,9])))
                                          (.gap 4 ![0,3,5,9]))))
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.tri 3 4 9)
                                         (.branch 5 9
                                          (.branch 6 9
                                           (.tri 3 6 9)
                                           (.branch 7 9
                                            (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                          (.gap 4 ![0,4,5,9])))
                                        (.branch 5 9
                                         (.branch 6 9
                                          (.tri 5 6 9)
                                          (.branch 7 9
                                           (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                         (.gap 4 ![0,3,5,9])))))))
                                   (.gap 4 ![0,3,5,8]))))
                                (.branch 3 8
                                 (.tri 1 3 8)
                                 (.branch 5 8
                                  (.branch 7 8
                                   (.tri 5 7 8)
                                   (.branch 0 9
                                    (.star 0 5 ![1,2,6,7,9])
                                    (.branch 1 9
                                     (.branch 2 9
                                      (.perm 0xba8976543210 0xba8976543210)
                                      (.branch 3 9
                                       (.tri 1 3 9)
                                       (.branch 5 9
                                        (.branch 7 9
                                         (.tri 5 7 9)
                                         (.branch 8 9
                                          (.tri 1 8 9) (.gap 5 ![2,3,7,8,9])))
                                        (.gap 4 ![0,3,5,9]))))
                                     (.branch 2 9
                                      (.branch 3 9
                                       (.perm 0xba8796520413 0xba7986520413)
                                       (.branch 4 9
                                        (.tri 2 4 9)
                                        (.branch 5 9
                                         (.branch 6 9
                                          (.tri 5 6 9)
                                          (.branch 7 9
                                           (.tri 5 7 9) (.gap 5 ![1,4,6,7,9])))
                                         (.gap 4 ![0,3,5,9]))))
                                      (.branch 3 9
                                       (.branch 4 9
                                        (.tri 3 4 9)
                                        (.branch 5 9
                                         (.branch 6 9
                                          (.tri 3 6 9)
                                          (.branch 7 9
                                           (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                         (.gap 4 ![0,4,5,9])))
                                       (.branch 5 9
                                        (.branch 6 9
                                         (.tri 5 6 9)
                                         (.branch 7 9
                                          (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                        (.gap 4 ![0,3,5,9])))))))
                                  (.gap 4 ![0,3,5,8]))))
                               (.branch 2 8
                                (.branch 3 8
                                 (.perm 0xba9786520413 0xba9786520413)
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8) (.gap 5 ![1,4,6,7,8])))
                                   (.gap 4 ![0,3,5,8]))))
                                (.branch 3 8
                                 (.branch 4 8
                                  (.tri 3 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 3 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                   (.gap 4 ![0,4,5,8])))
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                  (.gap 4 ![0,3,5,8])))))))
                            (.gap 4 ![1,2,5,7]))))))
                       (.branch 1 7
                        (.branch 3 7
                         (.tri 1 3 7)
                         (.branch 5 7
                          (.branch 0 8
                           (.perm 0xba9786543210 0xba9786543210)
                           (.branch 3 8
                            (.perm 0xba9786520413 0xba9786520413)
                            (.branch 5 8
                             (.branch 7 8
                              (.tri 5 7 8)
                              (.branch 0 9
                               (.perm 0xba8796543210 0xba7986543210)
                               (.branch 3 9
                                (.perm 0xba8796520413 0xba7986520413)
                                (.branch 5 9
                                 (.branch 7 9
                                  (.tri 5 7 9)
                                  (.branch 8 9
                                   (.tri 5 8 9) (.gap 5 ![0,3,7,8,9])))
                                 (.gap 4 ![0,3,5,9])))))
                             (.gap 4 ![0,3,5,8]))))
                          (.gap 4 ![0,3,5,7])))
                        (.branch 2 7
                         (.branch 3 7
                          (.perm 0xba9876520413 0xba9876520413)
                          (.branch 4 7
                           (.tri 2 4 7)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 5 6 7)
                             (.branch 0 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.branch 3 8
                                 (.perm 0xba9786520413 0xba9786520413)
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 2 7 8) (.gap 5 ![1,4,6,7,8])))
                                   (.gap 4 ![0,3,5,8]))))
                                (.branch 3 8
                                 (.perm 0xba9786520413 0xba9786520413)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.branch 0 9
                                    (.perm 0xba8796543210 0xba7986543210)
                                    (.branch 1 9
                                     (.perm 0xba8796543210 0xba7986543210)
                                     (.branch 3 9
                                      (.perm 0xba8796520413 0xba7986520413)
                                      (.branch 4 9
                                       (.perm 0xba7986520413 0xba8796520413)
                                       (.branch 5 9
                                        (.branch 6 9
                                         (.tri 5 6 9)
                                         (.branch 7 9
                                          (.tri 5 7 9) (.gap 5 ![1,4,6,7,9])))
                                        (.gap 4 ![0,3,5,9]))))))
                                   (.gap 4 ![0,3,5,8]))
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8) (.gap 5 ![1,4,6,7,8])))
                                   (.gap 4 ![0,3,5,8]))))))))
                            (.gap 4 ![0,3,5,7]))))
                         (.branch 3 7
                          (.perm 0xba9876520413 0xba9876520413)
                          (.branch 5 7
                           (.branch 6 7
                            (.tri 5 6 7)
                            (.branch 0 8
                             (.perm 0xba9786543210 0xba9786543210)
                             (.branch 1 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 2 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 3 8
                                (.perm 0xba9786520413 0xba9786520413)
                                (.branch 5 8
                                 (.branch 6 8
                                  (.tri 5 6 8)
                                  (.branch 7 8
                                   (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                 (.gap 4 ![0,3,5,8])))))))
                           (.gap 4 ![0,3,5,7]))))))
                      (.gap 4 ![1,2,5,6])))
                    (.branch 4 6
                     (.perm 0xba9876534120 0xba9876534120)
                     (.branch 5 6
                      (.branch 0 7
                       (.branch 1 7
                        (.tri 0 1 7)
                        (.branch 2 7
                         (.tri 0 2 7)
                         (.branch 3 7
                          (.perm 0xba9867543210 0xba9867543210)
                          (.branch 4 7
                           (.perm 0xba9867534120 0xba9867534120)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 0 6 7)
                             (.branch 0 8
                              (.star 0 5 ![1,2,6,7,8])
                              (.branch 1 8
                               (.branch 2 8
                                (.perm 0xba9768542301 0xba9687542301)
                                (.branch 3 8
                                 (.tri 1 3 8)
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![2,3,6,7,8])))
                                  (.gap 4 ![0,3,5,8]))))
                               (.branch 2 8
                                (.perm 0xba9876534120 0xba9876534120)
                                (.branch 3 8
                                 (.branch 4 8
                                  (.tri 3 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                   (.gap 4 ![0,4,5,8])))
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                  (.gap 4 ![0,3,5,8])))))))
                            (.gap 4 ![1,2,5,7]))))))
                       (.branch 1 7
                        (.branch 2 7
                         (.perm 0xba9867542301 0xba9867542301)
                         (.branch 3 7
                          (.tri 1 3 7)
                          (.branch 4 7
                           (.perm 0xba9867524031 0xba9867531402)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 5 6 7)
                             (.branch 0 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 1 8
                               (.perm 0xba9687542301 0xba9768542301)
                               (.branch 2 8
                                (.branch 3 8
                                 (.perm 0xba9768513042 0xba9687513042)
                                 (.branch 4 8
                                  (.tri 2 4 8)
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 5 7 8)
                                     (.branch 0 9
                                      (.perm 0xba8796543210 0xba7986543210)
                                      (.branch 2 9
                                       (.perm 0xba7698531402 0xba7698524031)
                                       (.branch 3 9
                                        (.branch 4 9
                                         (.tri 3 4 9)
                                         (.branch 5 9
                                          (.branch 6 9
                                           (.tri 5 6 9)
                                           (.branch 7 9
                                            (.tri 5 7 9) (.hit ![2,15,0,3,13,1,12,14,8,9])))
                                          (.gap 4 ![0,4,5,9])))
                                        (.branch 5 9
                                         (.branch 6 9
                                          (.tri 5 6 9)
                                          (.branch 7 9
                                           (.tri 5 7 9) (.gap 5 ![2,3,6,7,9])))
                                         (.gap 4 ![0,3,5,9])))))))
                                   (.gap 4 ![0,3,5,8]))))
                                (.branch 3 8
                                 (.perm 0xba9867542301 0xba9867542301)
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![2,3,6,7,8])))
                                  (.gap 4 ![0,3,5,8])))))))
                            (.gap 4 ![0,3,5,7])))))
                        (.branch 2 7
                         (.perm 0xba9876534120 0xba9876534120)
                         (.branch 3 7
                          (.branch 4 7
                           (.tri 3 4 7)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 5 6 7)
                             (.branch 0 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.perm 0xba9786534120 0xba9786534120)
                                (.branch 3 8
                                 (.perm 0xba9687520413 0xba9768520413)
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                  (.gap 4 ![0,3,5,8])))))))
                            (.gap 4 ![0,4,5,7])))
                          (.branch 5 7
                           (.branch 6 7
                            (.tri 5 6 7)
                            (.branch 0 8
                             (.perm 0xba9786543210 0xba9786543210)
                             (.branch 1 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 2 8
                               (.perm 0xba9786534120 0xba9786534120)
                               (.branch 3 8
                                (.perm 0xba9786543210 0xba9786543210)
                                (.branch 5 8
                                 (.branch 6 8
                                  (.tri 5 6 8)
                                  (.branch 7 8
                                   (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                 (.gap 4 ![0,3,5,8])))))))
                           (.gap 4 ![0,3,5,7]))))))
                      (.gap 4 ![1,2,5,6]))))))
                 (.branch 3 6
                  (.perm 0xba9876520413 0xba9876520413)
                  (.branch 5 6
                   (.branch 0 7
                    (.perm 0xba9867543210 0xba9867543210)
                    (.branch 3 7
                     (.perm 0xba9867520413 0xba9867520413)
                     (.branch 5 7
                      (.branch 6 7
                       (.tri 5 6 7)
                       (.branch 0 8
                        (.perm 0xba9768543210 0xba9687543210)
                        (.branch 3 8
                         (.perm 0xba9768520413 0xba9687520413)
                         (.branch 5 8
                          (.branch 6 8
                           (.tri 5 6 8)
                           (.branch 7 8
                            (.tri 5 7 8) (.gap 5 ![0,3,6,7,8])))
                          (.gap 4 ![0,3,5,8])))))
                      (.gap 4 ![0,3,5,7]))))
                   (.gap 4 ![0,3,5,6]))))))
              (.branch 3 5
               (.branch 4 5
                (.branch 0 6
                 (.branch 1 6
                  (.tri 0 1 6)
                  (.branch 2 6
                   (.tri 0 2 6)
                   (.branch 3 6
                    (.branch 5 6
                     (.tri 3 5 6) (.gap 4 ![1,2,5,6]))
                    (.branch 4 6
                     (.perm 0xba9876534120 0xba9876534120)
                     (.branch 5 6
                      (.branch 0 7
                       (.branch 1 7
                        (.tri 0 1 7)
                        (.branch 2 7
                         (.tri 0 2 7)
                         (.branch 3 7
                          (.perm 0xba9867543210 0xba9867543210)
                          (.branch 4 7
                           (.perm 0xba9867534120 0xba9867534120)
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 0 6 7)
                             (.branch 0 8
                              (.star 0 5 ![1,2,6,7,8])
                              (.branch 1 8
                               (.branch 2 8
                                (.perm 0xba9768452301 0xba9687452301)
                                (.branch 3 8
                                 (.tri 1 3 8)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.tri 4 5 8)
                                   (.branch 6 8
                                    (.branch 7 8
                                     (.branch 0 9
                                      (.star 0 5 ![1,2,6,7,9])
                                      (.branch 1 9
                                       (.branch 2 9
                                        (.perm 0xba8769452301 0xba6987452301)
                                        (.branch 3 9
                                         (.tri 1 3 9)
                                         (.branch 4 9
                                          (.branch 5 9
                                           (.tri 4 5 9)
                                           (.branch 6 9
                                            (.branch 8 9
                                             (.tri 1 8 9)
                                             (.branch 0 10
                                              (.star 0 5 ![1,2,6,7,10])
                                              (.branch 1 10
                                               (.star 1 5 ![0,3,8,9,10])
                                               (.branch 2 10
                                                (.branch 3 10
                                                 (.branch 4 10
                                                  (.tri 2 4 10)
                                                  (.branch 5 10
                                                   (.tri 3 5 10)
                                                   (.branch 6 10
                                                    (.star 6 5 ![0,5,8,9,10])
                                                    (.branch 7 10
                                                     (.branch 8 10
                                                      (.tri 7 8 10)
                                                      (.branch 9 10
                                                       (.branch 0 11
                                                        (.star 0 5 ![1,2,6,7,11])
                                                        (.branch 1 11
                                                         (.star 1 5 ![0,3,8,9,11])
                                                         (.branch 2 11
                                                          (.branch 4 11
                                                           (.tri 2 4 11)
                                                           (.branch 6 11
                                                            (.star 6 5 ![0,5,8,9,11])
                                                            (.branch 7 11
                                                             (.star 7 5 ![0,5,8,10,11]) (.gap 5 ![1,4,6,7,11]))))
                                                          (.branch 3 11
                                                           (.perm 0xba7698452301 0xba7698452301)
                                                           (.branch 4 11
                                                            (.star 4 5 ![2,5,8,9,11]) (.gap 4 ![0,3,4,11]))))))
                                                       (.gap 5 ![0,5,8,9,10])))
                                                     (.gap 5 ![1,4,6,7,10])))))
                                                 (.branch 4 10
                                                  (.tri 2 4 10) (.gap 4 ![0,3,4,10])))
                                                (.branch 3 10
                                                 (.perm 0xba7698452301 0xba7698452301)
                                                 (.branch 4 10
                                                  (.star 4 5 ![2,5,8,9,10]) (.gap 4 ![0,3,4,10])))))))
                                            (.branch 7 9
                                             (.perm 0xba9867543210 0xba9867543210) (.gap 5 ![2,3,6,7,9]))))
                                          (.gap 4 ![0,3,4,9]))))
                                       (.branch 2 9
                                        (.branch 3 9
                                         (.branch 4 9
                                          (.tri 2 4 9)
                                          (.branch 5 9
                                           (.tri 3 5 9)
                                           (.branch 6 9
                                            (.branch 7 9
                                             (.branch 0 10
                                              (.star 0 5 ![1,2,6,7,10])
                                              (.branch 3 10
                                               (.perm 0xb8a976021435 0xb98a76021435)
                                               (.branch 4 10
                                                (.perm 0xb9a876012345 0xb9a876012345) (.gap 4 ![0,3,4,10]))))
                                             (.branch 0 10
                                              (.star 0 5 ![1,2,6,7,10])
                                              (.branch 1 10
                                               (.perm 0xb9a876543210 0xb9a876543210)
                                               (.branch 2 10
                                                (.branch 4 10
                                                 (.tri 2 4 10)
                                                 (.branch 6 10
                                                  (.star 6 5 ![0,5,8,9,10]) (.hit ![4,15,16,5,8,9,13,12,2,3])))
                                                (.branch 3 10
                                                 (.perm 0xba9876012345 0xba9876012345)
                                                 (.branch 4 10
                                                  (.perm 0xb9a876012345 0xb9a876012345) (.gap 4 ![0,3,4,10])))))))
                                            (.branch 7 9
                                             (.perm 0xba9867543210 0xba9867543210) (.gap 5 ![1,4,6,7,9])))))
                                         (.branch 4 9
                                          (.tri 2 4 9) (.gap 4 ![0,3,4,9])))
                                        (.branch 3 9
                                         (.perm 0xba9876012345 0xba9876012345)
                                         (.branch 4 9
                                          (.perm 0xba9876012345 0xba9876012345) (.gap 4 ![0,3,4,9]))))))
                                     (.branch 0 9
                                      (.star 0 5 ![1,2,6,7,9])
                                      (.branch 1 9
                                       (.branch 2 9
                                        (.perm 0xba8769452301 0xba6987452301)
                                        (.branch 3 9
                                         (.tri 1 3 9)
                                         (.branch 4 9
                                          (.branch 6 9
                                           (.perm 0xba7698452301 0xba7698452301) (.hit ![2,14,15,3,6,7,13,12,4,5]))
                                          (.gap 4 ![0,3,4,9]))))
                                       (.branch 2 9
                                        (.branch 3 9
                                         (.branch 4 9
                                          (.tri 2 4 9)
                                          (.branch 6 9
                                           (.branch 0 10
                                            (.star 0 5 ![1,2,6,7,10])
                                            (.branch 3 10
                                             (.perm 0xb8a976021435 0xb98a76021435)
                                             (.branch 4 10
                                              (.perm 0xb9a876012345 0xb9a876012345) (.gap 4 ![0,3,4,10]))))
                                           (.branch 7 9
                                            (.branch 0 10
                                             (.star 0 5 ![1,2,6,7,10])
                                             (.branch 3 10
                                              (.perm 0xb8a967021435 0xb98a67021435)
                                              (.branch 4 10
                                               (.perm 0xb9a876012345 0xb9a876012345) (.gap 4 ![0,3,4,10]))))
                                            (.gap 5 ![1,4,6,7,9]))))
                                         (.branch 4 9
                                          (.tri 2 4 9) (.gap 4 ![0,3,4,9])))
                                        (.branch 3 9
                                         (.perm 0xba9876012345 0xba9876012345)
                                         (.branch 4 9
                                          (.perm 0xba9876012345 0xba9876012345) (.gap 4 ![0,3,4,9])))))))
                                    (.branch 7 8
                                     (.perm 0xba9867543210 0xba9867543210) (.gap 5 ![2,3,6,7,8]))))
                                  (.gap 4 ![0,3,4,8]))))
                               (.branch 3 8
                                (.perm 0xba9876021435 0xba9876021435)
                                (.branch 4 8
                                 (.perm 0xba9876012345 0xba9876012345) (.gap 4 ![0,3,4,8]))))))
                            (.gap 4 ![1,2,5,7]))))))
                       (.branch 1 7
                        (.branch 2 7
                         (.perm 0xba9867452301 0xba9867452301)
                         (.branch 3 7
                          (.tri 1 3 7)
                          (.branch 4 7
                           (.branch 5 7
                            (.tri 4 5 7)
                            (.branch 0 8
                             (.perm 0xba9786543210 0xba9786543210)
                             (.branch 1 8
                              (.perm 0xba9687452301 0xba9768452301)
                              (.branch 2 8
                               (.branch 3 8
                                (.branch 0 9
                                 (.perm 0xba8796543210 0xba7986543210)
                                 (.branch 3 9
                                  (.perm 0xba7698240513 0xba7698240513)
                                  (.branch 4 9
                                   (.perm 0xba8697130524 0xba7968204153) (.gap 4 ![0,3,4,9]))))
                                (.branch 4 8
                                 (.tri 2 4 8) (.gap 4 ![0,3,4,8])))
                               (.branch 3 8
                                (.perm 0xba9867452301 0xba9867452301)
                                (.branch 4 8
                                 (.perm 0xba9687130524 0xba9768204153) (.gap 4 ![0,3,4,8])))))))
                           (.gap 4 ![0,3,4,7]))))
                        (.branch 3 7
                         (.perm 0xba9876021435 0xba9876021435)
                         (.branch 4 7
                          (.perm 0xba9876012345 0xba9876012345) (.gap 4 ![0,3,4,7])))))
                      (.gap 4 ![1,2,5,6]))))))
                 (.branch 3 6
                  (.perm 0xba9876240513 0xba9876240513)
                  (.branch 4 6
                   (.perm 0xba9876130524 0xba9876204153) (.gap 4 ![0,3,4,6]))))
                (.branch 0 6
                 (.branch 1 6
                  (.tri 0 1 6)
                  (.branch 2 6
                   (.tri 0 2 6)
                   (.branch 3 6
                    (.branch 5 6
                     (.tri 3 5 6) (.gap 4 ![1,2,5,6]))
                    (.branch 4 6
                     (.branch 0 7
                      (.branch 1 7
                       (.tri 0 1 7)
                       (.branch 2 7
                        (.tri 0 2 7)
                        (.branch 5 7
                         (.branch 6 7
                          (.tri 0 6 7)
                          (.branch 0 8
                           (.star 0 5 ![1,2,6,7,8])
                           (.branch 1 8
                            (.branch 2 8
                             (.perm 0xba9768452301 0xba9687452301)
                             (.branch 3 8
                              (.tri 1 3 8)
                              (.branch 4 8
                               (.branch 6 8
                                (.tri 4 6 8)
                                (.branch 0 9
                                 (.star 0 5 ![1,2,6,7,9])
                                 (.branch 1 9
                                  (.branch 2 9
                                   (.perm 0xba8769452301 0xba6987452301)
                                   (.branch 3 9
                                    (.tri 1 3 9)
                                    (.branch 4 9
                                     (.branch 6 9
                                      (.tri 4 6 9)
                                      (.branch 8 9
                                       (.tri 1 8 9) (.gap 5 ![2,3,6,8,9])))
                                     (.gap 4 ![0,3,4,9]))))
                                  (.branch 2 9
                                   (.branch 3 9
                                    (.branch 4 9
                                     (.tri 2 4 9)
                                     (.branch 5 9
                                      (.tri 3 5 9) (.gap 4 ![0,4,5,9])))
                                    (.branch 4 9
                                     (.tri 2 4 9) (.gap 4 ![0,3,4,9])))
                                   (.branch 3 9
                                    (.branch 5 9
                                     (.tri 3 5 9) (.gap 4 ![1,2,5,9]))
                                    (.branch 4 9
                                     (.branch 5 9
                                      (.branch 6 9
                                       (.tri 4 6 9)
                                       (.branch 7 9
                                        (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                      (.gap 4 ![1,2,5,9]))
                                     (.gap 4 ![0,3,4,9])))))))
                               (.gap 4 ![0,3,4,8]))))
                            (.branch 2 8
                             (.branch 3 8
                              (.branch 4 8
                               (.tri 2 4 8)
                               (.branch 5 8
                                (.tri 3 5 8) (.gap 4 ![0,4,5,8])))
                              (.branch 4 8
                               (.tri 2 4 8) (.gap 4 ![0,3,4,8])))
                             (.branch 3 8
                              (.branch 5 8
                               (.tri 3 5 8) (.gap 4 ![1,2,5,8]))
                              (.branch 4 8
                               (.branch 5 8
                                (.branch 6 8
                                 (.tri 4 6 8)
                                 (.branch 7 8
                                  (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                                (.gap 4 ![1,2,5,8]))
                               (.gap 4 ![0,3,4,8])))))))
                         (.gap 4 ![1,2,5,7]))))
                      (.branch 1 7
                       (.branch 2 7
                        (.perm 0xba9867452301 0xba9867452301)
                        (.branch 3 7
                         (.tri 1 3 7)
                         (.branch 4 7
                          (.branch 6 7
                           (.tri 4 6 7)
                           (.branch 0 8
                            (.perm 0xba9786543210 0xba9786543210)
                            (.branch 1 8
                             (.branch 2 8
                              (.perm 0xba9768452301 0xba9687452301)
                              (.branch 3 8
                               (.tri 1 3 8)
                               (.branch 4 8
                                (.branch 6 8
                                 (.tri 4 6 8)
                                 (.branch 7 8
                                  (.tri 1 7 8) (.gap 5 ![2,3,6,7,8])))
                                (.gap 4 ![0,3,4,8]))))
                             (.branch 2 8
                              (.branch 3 8
                               (.branch 4 8
                                (.tri 2 4 8)
                                (.branch 5 8
                                 (.tri 3 5 8) (.gap 4 ![0,4,5,8])))
                               (.branch 4 8
                                (.tri 2 4 8) (.gap 4 ![0,3,4,8])))
                              (.branch 3 8
                               (.branch 5 8
                                (.tri 3 5 8) (.gap 4 ![1,2,5,8]))
                               (.branch 4 8
                                (.branch 6 8
                                 (.tri 4 6 8)
                                 (.branch 7 8
                                  (.tri 4 7 8) (.gap 5 ![2,3,6,7,8])))
                                (.gap 4 ![0,3,4,8])))))))
                          (.gap 4 ![0,3,4,7]))))
                       (.branch 2 7
                        (.branch 3 7
                         (.branch 4 7
                          (.tri 2 4 7)
                          (.branch 5 7
                           (.tri 3 5 7) (.gap 4 ![0,4,5,7])))
                         (.branch 4 7
                          (.tri 2 4 7) (.gap 4 ![0,3,4,7])))
                        (.branch 3 7
                         (.branch 5 7
                          (.tri 3 5 7) (.gap 4 ![1,2,5,7]))
                         (.branch 4 7
                          (.branch 6 7
                           (.tri 4 6 7)
                           (.branch 0 8
                            (.perm 0xba9786543210 0xba9786543210)
                            (.branch 1 8
                             (.perm 0xba9786543210 0xba9786543210)
                             (.branch 2 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 3 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 4 8
                                (.branch 6 8
                                 (.tri 4 6 8)
                                 (.branch 7 8
                                  (.tri 4 7 8) (.gap 5 ![1,2,6,7,8])))
                                (.gap 4 ![0,3,4,8])))))))
                          (.gap 4 ![0,3,4,7]))))))
                     (.branch 5 6
                      (.branch 0 7
                       (.branch 1 7
                        (.tri 0 1 7)
                        (.branch 2 7
                         (.tri 0 2 7)
                         (.branch 5 7
                          (.branch 6 7
                           (.tri 0 6 7)
                           (.branch 0 8
                            (.star 0 5 ![1,2,6,7,8])
                            (.branch 1 8
                             (.branch 0 9
                              (.star 0 5 ![1,2,6,7,9])
                              (.branch 1 9
                               (.branch 0 10
                                (.star 0 5 ![1,2,6,7,10])
                                (.branch 1 10
                                 (.star 1 5 ![0,3,8,9,10])
                                 (.branch 2 10
                                  (.branch 3 10
                                   (.branch 4 10
                                    (.tri 2 4 10)
                                    (.branch 5 10
                                     (.tri 3 5 10) (.gap 4 ![0,4,5,10])))
                                   (.branch 4 10
                                    (.tri 2 4 10) (.gap 4 ![0,3,4,10])))
                                  (.branch 5 10
                                   (.branch 6 10
                                    (.tri 5 6 10)
                                    (.branch 7 10
                                     (.tri 5 7 10) (.gap 5 ![1,2,6,7,10])))
                                   (.gap 4 ![1,2,5,10])))))
                               (.branch 2 9
                                (.branch 3 9
                                 (.branch 4 9
                                  (.tri 2 4 9)
                                  (.branch 5 9
                                   (.tri 3 5 9) (.gap 4 ![0,4,5,9])))
                                 (.branch 4 9
                                  (.tri 2 4 9) (.gap 4 ![0,3,4,9])))
                                (.branch 5 9
                                 (.branch 6 9
                                  (.tri 5 6 9)
                                  (.branch 7 9
                                   (.tri 5 7 9) (.gap 5 ![1,2,6,7,9])))
                                 (.gap 4 ![1,2,5,9])))))
                             (.branch 2 8
                              (.branch 3 8
                               (.branch 4 8
                                (.tri 2 4 8)
                                (.branch 5 8
                                 (.tri 3 5 8) (.gap 4 ![0,4,5,8])))
                               (.branch 4 8
                                (.tri 2 4 8) (.gap 4 ![0,3,4,8])))
                              (.branch 5 8
                               (.branch 6 8
                                (.tri 5 6 8)
                                (.branch 7 8
                                 (.tri 5 7 8) (.gap 5 ![1,2,6,7,8])))
                               (.gap 4 ![1,2,5,8]))))))
                          (.gap 4 ![1,2,5,7]))))
                       (.branch 1 7
                        (.branch 2 7
                         (.perm 0xba9867452301 0xba9867452301)
                         (.branch 3 7
                          (.tri 1 3 7)
                          (.branch 4 7
                           (.branch 5 7
                            (.perm 0xba9867452301 0xba9867452301)
                            (.branch 0 8
                             (.perm 0xba9786543210 0xba9786543210)
                             (.branch 1 8
                              (.perm 0xba9687452301 0xba9768452301)
                              (.branch 2 8
                               (.branch 3 8
                                (.branch 4 8
                                 (.tri 2 4 8)
                                 (.branch 5 8
                                  (.tri 3 5 8) (.gap 4 ![0,4,5,8])))
                                (.branch 4 8
                                 (.tri 2 4 8) (.gap 4 ![0,3,4,8])))
                               (.branch 3 8
                                (.perm 0xba9867452301 0xba9867452301)
                                (.branch 4 8
                                 (.branch 5 8
                                  (.branch 6 8
                                   (.tri 5 6 8)
                                   (.branch 7 8
                                    (.tri 4 7 8)
                                    (.branch 1 9
                                     (.perm 0xba8697452301 0xba7968452301)
                                     (.branch 2 9
                                      (.perm 0xba8976543210 0xba8976543210)
                                      (.branch 3 9
                                       (.perm 0xba8967452301 0xba8967452301)
                                       (.branch 5 9
                                        (.branch 6 9
                                         (.tri 5 6 9) (.hit ![2,13,15,3,6,7,14,12,4,5]))
                                        (.gap 4 ![1,2,5,9])))))))
                                  (.gap 4 ![1,2,5,8]))
                                 (.gap 4 ![0,3,4,8])))))))
                           (.gap 4 ![0,3,4,7]))))
                        (.branch 2 7
                         (.branch 3 7
                          (.branch 4 7
                           (.tri 2 4 7)
                           (.branch 5 7
                            (.tri 3 5 7) (.gap 4 ![0,4,5,7])))
                          (.branch 4 7
                           (.tri 2 4 7) (.gap 4 ![0,3,4,7])))
                         (.branch 3 7
                          (.branch 5 7
                           (.tri 3 5 7) (.gap 4 ![1,2,5,7]))
                          (.branch 4 7
                           (.branch 5 7
                            (.branch 6 7
                             (.tri 5 6 7)
                             (.branch 0 8
                              (.perm 0xba9786543210 0xba9786543210)
                              (.branch 1 8
                               (.perm 0xba9786543210 0xba9786543210)
                               (.branch 2 8
                                (.perm 0xba9786543210 0xba9786543210)
                                (.branch 3 8
                                 (.perm 0xba9786543210 0xba9786543210)
                                 (.branch 4 8
                                  (.branch 5 8
                                   (.branch 6 8
                                    (.tri 5 6 8)
                                    (.branch 7 8
                                     (.tri 4 7 8) (.gap 5 ![1,2,6,7,8])))
                                   (.gap 4 ![1,2,5,8]))
                                  (.gap 4 ![0,3,4,8])))))))
                            (.gap 4 ![1,2,5,7]))
                           (.gap 4 ![0,3,4,7]))))))
                      (.gap 4 ![1,2,5,6]))))))
                 (.branch 1 6
                  (.perm 0xba9876452301 0xba9876452301)
                  (.branch 2 6
                   (.branch 3 6
                    (.branch 4 6
                     (.tri 2 4 6)
                     (.branch 5 6
                      (.tri 3 5 6) (.gap 4 ![0,4,5,6])))
                    (.branch 4 6
                     (.tri 2 4 6) (.gap 4 ![0,3,4,6])))
                   (.branch 3 6
                    (.perm 0xba9876452301 0xba9876452301)
                    (.branch 4 6
                     (.branch 0 7
                      (.perm 0xba9867543210 0xba9867543210)
                      (.branch 3 7
                       (.perm 0xba9867452301 0xba9867452301)
                       (.branch 4 7
                        (.branch 6 7
                         (.tri 4 6 7)
                         (.branch 0 8
                          (.perm 0xba9768543210 0xba9687543210)
                          (.branch 3 8
                           (.perm 0xba9768452301 0xba9687452301)
                           (.branch 4 8
                            (.branch 6 8
                             (.tri 4 6 8)
                             (.branch 7 8
                              (.tri 4 7 8) (.gap 5 ![0,3,6,7,8])))
                            (.gap 4 ![0,3,4,8])))))
                        (.gap 4 ![0,3,4,7]))))
                     (.gap 4 ![0,3,4,6])))))))
               (.branch 4 5
                (.perm 0xba9876534120 0xba9876534120) (.gap 4 ![0,3,4,5])))))
            (.branch 2 5
             (.perm 0xba9876453210 0xba9876453210)
             (.branch 3 4
              (.perm 0xba9876542301 0xba9876542301)
              (.branch 3 5
               (.perm 0xba9876452301 0xba9876452301)
               (.branch 4 5
                (.branch 0 6
                 (.branch 1 6
                  (.tri 0 1 6)
                  (.branch 2 6
                   (.tri 0 2 6)
                   (.branch 4 6
                    (.branch 5 6
                     (.tri 4 5 6) (.gap 4 ![1,2,5,6]))
                    (.gap 4 ![1,2,4,6]))))
                 (.branch 3 6
                  (.branch 0 7
                   (.perm 0xba9867543210 0xba9867543210)
                   (.branch 3 7
                    (.branch 0 8
                     (.perm 0xba9768543210 0xba9687543210)
                     (.branch 3 8
                      (.branch 0 9
                       (.perm 0xba8769543210 0xba6987543210)
                       (.branch 3 9
                        (.branch 0 10
                         (.perm 0xb9876a543210 0xb6a987543210)
                         (.branch 3 10
                          (.star 3 6 ![1,6,7,8,9,10])
                          (.branch 4 10
                           (.branch 5 10
                            (.tri 4 5 10) (.gap 4 ![0,3,5,10]))
                           (.gap 4 ![0,3,4,10]))))
                        (.branch 4 9
                         (.branch 5 9
                          (.tri 4 5 9) (.gap 4 ![0,3,5,9]))
                         (.gap 4 ![0,3,4,9]))))
                      (.branch 4 8
                       (.branch 5 8
                        (.tri 4 5 8) (.gap 4 ![0,3,5,8]))
                       (.gap 4 ![0,3,4,8]))))
                    (.branch 4 7
                     (.branch 5 7
                      (.tri 4 5 7) (.gap 4 ![0,3,5,7]))
                     (.gap 4 ![0,3,4,7]))))
                  (.branch 4 6
                   (.branch 5 6
                    (.tri 4 5 6) (.gap 4 ![0,3,5,6]))
                   (.gap 4 ![0,3,4,6]))))
                (.gap 4 ![0,3,4,5])))))))))
        (.branch 1 4
         (.perm 0xba9876534210 0xba9876534210)
         (.branch 1 5
          (.perm 0xba9876435210 0xba9876354210)
          (.branch 2 3
           (.perm 0xba9876543120 0xba9876543120)
           (.branch 2 4
            (.perm 0xba9876534120 0xba9876534120)
            (.branch 2 5
             (.perm 0xba9876435120 0xba9876354120)
             (.branch 3 4
              (.branch 3 5
               (.branch 4 5
                (.tri 3 4 5) (.gap 4 ![1,2,4,5]))
               (.gap 4 ![1,2,3,5]))
              (.gap 4 ![1,2,3,4]))))))))))))
   (.branch 0 3
    (.perm 0xba9876542310 0xba9876542310)
    (.branch 0 4
     (.perm 0xba9876532410 0xba9876524310)
     (.branch 0 5
      (.perm 0xba9876432510 0xba9876254310)
      (.branch 1 2
       (.perm 0xba9876543201 0xba9876543201)
       (.branch 1 3
        (.perm 0xba9876542301 0xba9876542301)
        (.branch 1 4
         (.perm 0xba9876532401 0xba9876524301)
         (.branch 1 5
          (.perm 0xba9876432501 0xba9876254301)
          (.branch 2 3
           (.branch 2 4
            (.perm 0xba9876510432 0xba9876521043)
            (.branch 2 5
             (.perm 0xba9876410532 0xba9876251043)
             (.branch 3 4
              (.perm 0xba9876510423 0xba9876520143)
              (.branch 3 5
               (.perm 0xba9876410523 0xba9876250143)
               (.branch 4 5
                (.branch 0 6
                 (.branch 1 6
                  (.tri 0 1 6)
                  (.branch 2 6
                   (.branch 3 6
                    (.tri 2 3 6)
                    (.branch 4 6
                     (.branch 5 6
                      (.tri 4 5 6) (.gap 4 ![1,3,5,6]))
                     (.gap 4 ![1,3,4,6])))
                   (.branch 4 6
                    (.perm 0xba9876325410 0xba9876325410) (.gap 4 ![1,2,4,6]))))
                 (.branch 2 6
                  (.perm 0xba9876541032 0xba9876541032)
                  (.branch 4 6
                   (.perm 0xba9876321054 0xba9876105432) (.gap 4 ![0,2,4,6]))))
                (.gap 4 ![0,2,4,5]))))))
           (.branch 2 4
            (.perm 0xba9876534210 0xba9876534210)
            (.branch 3 4
             (.perm 0xba9876524310 0xba9876532410) (.gap 4 ![0,2,3,4]))))))))))))
  (.branch 0 2
   (.perm 0xba9876543120 0xba9876543120)
   (.branch 0 3
    (.perm 0xba9876542130 0xba9876541320)
    (.branch 1 2
     (.perm 0xba9876543021 0xba9876543102)
     (.branch 1 3
      (.perm 0xba9876542031 0xba9876541302)
      (.branch 2 3
       (.perm 0xba9876541032 0xba9876541032) (.gap 4 ![0,1,2,3])))))))

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
lemma check12 : check (n := 12) (by decide) order12 0 0 cert12 = true := by decide +kernel


lemma allOrders {Q : SimpleGraph (Fin n)} (hl : 10 ≤ n) (hu : n ≤ 12) (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset (Fin n), Q.IsIndepSet (A : Set (Fin n)) → (∑ i ∈ A, w i) ≤ 6) :
    Goal hl Q id := by
  have hs : n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hs with rfl | rfl | rfl
  · exact solution hu ht hi _ _ check10
  · exact solution hu ht hi _ _ check11
  · exact solution hu ht hi _ _ check12

end SixWeight

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hl hu
  dsimp only
  intro Q ht _ hi _
  obtain ⟨f,h⟩ := SixWeight.allOrders hl hu ht.1 hi
  refine ⟨f,fun i j hij hm => h i j hij ?_⟩
  simp only [SixWeight.required, hm, Bool.not_false]
