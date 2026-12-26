import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Polymath45
-- H3 := ∀ Q:SimpleGraph (Fin 9),Q.CliqueFree 3→  (∀ A:Finset (Fin 9),Q.IsIndepSet (A:Set (Fin 9))→A.card≤4)→  ∀ y:Fin 9,Q.degree y≤1→  ∃ f:Fin 8↪Fin 9,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (f i) (f j)


/-!
First order the vertices so the last one is the specified leaf (or isolated vertex),
the first seven are non-neighbours of it, and the first three form an independent set.
Among the other four non-neighbours there must be an edge, whose endpoints have
distinct neighbours in the first triple. We can therefore insist on the edges
03, 14, 34. The short decision tree below finishes from that normal form.
A branch asks one adjacency question. Leaves exhibit an actual triangle, an
independent five-set, or a permutation of eight vertices meeting all the required
nonedges. Only the verified leaves matter, and no negative search result is used.
-/

namespace NineVertex
open Finset SimpleGraph

abbrev V := Fin 9
def index (a b : V) : ℕ := 9 * a.val + b.val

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

inductive Tree where
  | branch (a b : V) (yes no : Tree)
  | tri (a b c : V)
  | gap (p : Fin 5 → V)
  | hit (p : Fin 8 → V)

def check (s t : ℕ) : Tree → Bool
  | .branch a b l r => check (addPair s a b) t l && check s (addPair t a b) r
  | .tri a b c => s.testBit (index a b) && s.testBit (index a c) && s.testBit (index b c)
  | .gap p => decide (∀ i j, i ≠ j → p i ≠ p j ∧ t.testBit (index (p i) (p j)) = true)
  | .hit p => decide (∀ i j, i < j → p i ≠ p j ∧
      ((72057645653176374 : ℕ).testBit (i.val * 10 + j.val) = false →
        t.testBit (index (p i) (p j)) = true))

def Goal (Q : SimpleGraph V) : Prop :=
  ∃ f : Fin 8 ↪ V, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ Q.Adj (f i) (f j)

lemma sound {Q : SimpleGraph V} (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset V, Q.IsIndepSet (A : Set V) → A.card ≤ 4)
    (v : V ↪ V) (c : Tree) (s t : ℕ)
    (hs : supports s fun i j => Q.Adj (v i) (v j))
    (hn : supports t fun i j => ¬ Q.Adj (v i) (v j))
    (hc : check s t c = true) : Goal Q := by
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
    let f : Fin 5 ↪ V := ⟨p, fun {i j} he => by
      by_contra h
      exact (hc i j h).1 he⟩
    have h := hi (univ.map (f.trans v)) (by
      intro a ha b hb hne
      obtain ⟨i, -, rfl⟩ := mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := mem_map.mp hb
      exact hn (p i) (p j) (hc i j (fun h => hne (by rw [h]))).2)
    simp at h
  | hit p =>
    simp only [check, decide_eq_true_eq] at hc
    let f : Fin 8 ↪ V := ⟨p, fun {i j} he => by
      rcases lt_trichotomy i j with h | h | h
      · exact ((hc i j h).1 he).elim
      · exact h
      · exact ((hc j i h).1 he.symm).elim⟩
    exact ⟨f.trans v, fun i j hij h => hn _ _ ((hc i j hij).2 h)⟩

def yes : ℕ := addPair (addPair (addPair 0 0 3) 1 4) 3 4
def no : ℕ := addPair (addPair (addPair (addPair (addPair (addPair (addPair
  (addPair (addPair (addPair 0 0 1) 0 2) 1 2) 0 8) 1 8) 2 8) 3 8) 4 8) 5 8) 6 8

def certificate : Tree :=
  (.branch 0 4
  (.tri 0 3 4)
  (.branch 1 3
    (.tri 1 3 4)
    (.branch 3 5
      (.branch 4 5
        (.tri 3 4 5)
        (.branch 0 5
          (.tri 0 3 5)
          (.branch 2 5
            (.branch 2 3
              (.tri 2 3 5)
              (.branch 3 6
                (.branch 4 6
                  (.tri 3 4 6)
                  (.branch 5 6
                    (.tri 3 5 6)
                    (.branch 0 6
                      (.tri 0 3 6) (.gap ![0,4,5,6,8]))))
                (.branch 1 6
                  (.branch 4 6
                    (.tri 1 4 6)
                    (.branch 5 6
                      (.branch 2 6
                        (.tri 2 5 6) (.hit ![5,1,6,4,2,3,0,8]))
                      (.branch 0 6
                        (.branch 1 5
                          (.branch 2 4
                            (.branch 2 6
                              (.branch 1 7
                                (.branch 4 7
                                  (.tri 1 4 7)
                                  (.branch 5 7
                                    (.tri 1 5 7)
                                    (.branch 6 7
                                      (.tri 1 6 7)
                                      (.branch 0 7
                                        (.branch 3 7
                                          (.tri 0 3 7) (.hit ![2,7,4,1,6,5,3,8]))
                                        (.hit ![2,7,4,1,5,6,0,8])))))
                                (.branch 2 7
                                  (.branch 4 7
                                    (.tri 2 4 7)
                                    (.branch 5 7
                                      (.tri 2 5 7)
                                      (.branch 6 7
                                        (.tri 2 6 7)
                                        (.branch 0 7
                                          (.branch 3 7
                                            (.tri 0 3 7) (.hit ![2,7,4,1,6,5,3,8]))
                                          (.hit ![2,7,4,1,5,6,0,8])))))
                                  (.branch 3 7
                                    (.branch 0 7
                                      (.tri 0 3 7) (.hit ![5,7,3,4,1,2,0,8]))
                                    (.branch 0 7
                                      (.branch 6 7
                                        (.tri 0 6 7) (.hit ![5,7,1,4,3,2,6,8]))
                                      (.hit ![5,7,1,4,2,3,0,8])))))
                              (.hit ![5,1,6,4,2,3,0,8]))
                            (.hit ![3,0,6,1,4,5,2,8]))
                          (.hit ![3,0,6,2,5,4,1,8]))
                        (.gap ![0,4,5,6,8]))))
                  (.hit ![5,2,6,4,1,3,0,8]))))
            (.branch 2 4
              (.branch 1 5
                (.branch 2 3
                  (.tri 2 3 4)
                  (.branch 3 6
                    (.branch 4 6
                      (.tri 3 4 6)
                      (.branch 5 6
                        (.tri 3 5 6) (.hit ![3,0,6,1,5,4,2,8])))
                    (.branch 1 6
                      (.branch 4 6
                        (.tri 1 4 6)
                        (.branch 5 6
                          (.tri 1 5 6) (.hit ![3,0,6,1,5,4,2,8])))
                      (.hit ![6,2,4,3,0,5,1,8]))))
                (.gap ![0,1,2,5,8]))
              (.gap ![0,2,4,5,8])))))
      (.branch 4 6
        (.branch 3 6
          (.tri 3 4 6)
          (.branch 1 6
            (.tri 1 4 6)
            (.branch 2 6
              (.branch 2 4
                (.tri 2 4 6)
                (.branch 5 6
                  (.branch 4 5
                    (.tri 4 5 6)
                    (.branch 2 5
                      (.tri 2 5 6) (.hit ![6,0,5,3,2,4,1,8])))
                  (.branch 1 5
                    (.branch 4 5
                      (.tri 1 4 5)
                      (.branch 0 5
                        (.branch 0 6
                          (.branch 2 3
                            (.branch 2 5
                              (.branch 0 7
                                (.branch 3 7
                                  (.tri 0 3 7)
                                  (.branch 5 7
                                    (.tri 0 5 7)
                                    (.branch 6 7
                                      (.tri 0 6 7)
                                      (.branch 1 7
                                        (.branch 4 7
                                          (.tri 1 4 7) (.hit ![2,7,3,0,5,6,4,8]))
                                        (.hit ![2,7,3,0,6,5,1,8])))))
                                (.branch 2 7
                                  (.branch 3 7
                                    (.tri 2 3 7)
                                    (.branch 5 7
                                      (.tri 2 5 7)
                                      (.branch 6 7
                                        (.tri 2 6 7)
                                        (.branch 1 7
                                          (.branch 4 7
                                            (.tri 1 4 7) (.hit ![2,7,3,0,5,6,4,8]))
                                          (.hit ![2,7,3,0,6,5,1,8])))))
                                  (.branch 4 7
                                    (.branch 1 7
                                      (.tri 1 4 7) (.hit ![6,7,4,3,0,2,1,8]))
                                    (.branch 1 7
                                      (.branch 5 7
                                        (.tri 1 5 7) (.hit ![6,7,0,3,4,2,5,8]))
                                      (.hit ![6,7,0,3,2,4,1,8])))))
                              (.hit ![6,0,5,3,2,4,1,8]))
                            (.hit ![4,1,5,0,3,6,2,8]))
                          (.hit ![4,1,5,2,6,3,0,8]))
                        (.hit ![6,2,5,3,0,4,1,8])))
                    (.gap ![1,3,5,6,8]))))
              (.branch 2 3
                (.branch 0 6
                  (.branch 2 4
                    (.tri 2 3 4)
                    (.branch 5 6
                      (.branch 4 5
                        (.tri 4 5 6)
                        (.branch 0 5
                          (.tri 0 5 6) (.hit ![6,2,5,3,0,4,1,8])))
                      (.hit ![4,1,5,0,6,3,2,8])))
                  (.gap ![0,1,2,6,8]))
                (.gap ![1,2,3,6,8])))))
        (.branch 0 6
          (.branch 3 6
            (.tri 0 3 6)
            (.branch 1 5
              (.branch 4 5
                (.tri 1 4 5)
                (.branch 5 6
                  (.branch 0 5
                    (.tri 0 5 6)
                    (.branch 1 6
                      (.tri 1 5 6)
                      (.branch 2 3
                        (.branch 2 4
                          (.tri 2 3 4) (.hit ![6,2,5,3,0,4,1,8]))
                        (.hit ![5,2,6,4,1,3,0,8]))))
                  (.branch 2 3
                    (.branch 2 4
                      (.tri 2 3 4)
                      (.branch 2 5
                        (.branch 0 5
                          (.branch 1 6
                            (.branch 2 6
                              (.branch 0 7
                                (.branch 3 7
                                  (.tri 0 3 7)
                                  (.branch 5 7
                                    (.tri 0 5 7)
                                    (.branch 6 7
                                      (.tri 0 6 7)
                                      (.branch 1 7
                                        (.branch 4 7
                                          (.tri 1 4 7) (.hit ![2,7,3,0,5,6,4,8]))
                                        (.hit ![2,7,5,0,3,6,1,8])))))
                                (.branch 1 7
                                  (.branch 4 7
                                    (.tri 1 4 7)
                                    (.branch 5 7
                                      (.tri 1 5 7) (.hit ![6,7,2,3,4,0,5,8])))
                                  (.branch 2 7
                                    (.branch 3 7
                                      (.tri 2 3 7) (.hit ![6,7,2,5,1,0,3,8]))
                                    (.branch 3 7
                                      (.branch 4 7
                                        (.tri 3 4 7) (.hit ![6,7,0,5,2,1,4,8]))
                                      (.hit ![6,7,0,5,1,2,3,8])))))
                              (.hit ![1,4,3,0,6,5,2,8]))
                            (.hit ![2,3,4,0,6,5,1,8]))
                          (.hit ![2,4,3,1,5,6,0,8]))
                        (.hit ![1,4,3,0,5,6,2,8])))
                    (.branch 2 6
                      (.branch 0 5
                        (.branch 1 6
                          (.branch 2 4
                            (.branch 2 5
                              (.branch 0 7
                                (.branch 5 7
                                  (.tri 0 5 7)
                                  (.branch 6 7
                                    (.tri 0 6 7)
                                    (.branch 3 7
                                      (.tri 0 3 7) (.hit ![2,7,4,1,5,6,3,8]))))
                                (.branch 1 7
                                  (.branch 4 7
                                    (.tri 1 4 7)
                                    (.branch 5 7
                                      (.tri 1 5 7) (.hit ![2,7,6,1,4,5,0,8])))
                                  (.branch 2 7
                                    (.branch 4 7
                                      (.tri 2 4 7) (.hit ![6,7,2,5,0,1,4,8]))
                                    (.branch 3 7
                                      (.branch 4 7
                                        (.tri 3 4 7) (.hit ![6,7,1,5,0,2,4,8]))
                                      (.hit ![6,7,0,5,1,2,3,8])))))
                              (.hit ![1,3,4,0,5,6,2,8]))
                            (.hit ![6,0,3,5,2,1,4,8]))
                          (.hit ![2,3,4,0,6,5,1,8]))
                        (.hit ![2,4,3,1,5,6,0,8]))
                      (.hit ![1,3,4,0,6,5,2,8])))))
              (.branch 2 5
                (.branch 5 6
                  (.branch 2 6
                    (.tri 2 5 6)
                    (.branch 0 5
                      (.tri 0 5 6)
                      (.branch 2 3
                        (.branch 2 4
                          (.tri 2 3 4) (.hit ![5,0,6,3,2,4,1,8]))
                        (.branch 1 6
                          (.branch 2 4
                            (.branch 4 5
                              (.tri 2 4 5) (.hit ![4,1,6,0,3,2,5,8]))
                            (.hit ![5,3,4,0,2,6,1,8]))
                          (.gap ![1,2,3,6,8])))))
                  (.branch 1 6
                    (.branch 2 4
                      (.branch 2 3
                        (.tri 2 3 4)
                        (.branch 4 5
                          (.tri 2 4 5) (.hit ![2,3,4,0,5,6,1,8])))
                      (.branch 0 5
                        (.branch 2 3
                          (.branch 2 6
                            (.branch 4 5
                              (.branch 0 7
                                (.branch 3 7
                                  (.tri 0 3 7)
                                  (.branch 5 7
                                    (.tri 0 5 7)
                                    (.branch 6 7
                                      (.tri 0 6 7)
                                      (.branch 1 7
                                        (.branch 4 7
                                          (.tri 1 4 7) (.hit ![2,7,3,0,6,5,4,8]))
                                        (.hit ![2,7,3,0,5,6,1,8])))))
                                (.branch 2 7
                                  (.branch 3 7
                                    (.tri 2 3 7)
                                    (.branch 5 7
                                      (.tri 2 5 7)
                                      (.branch 6 7
                                        (.tri 2 6 7)
                                        (.branch 1 7
                                          (.branch 4 7
                                            (.tri 1 4 7) (.hit ![2,7,3,0,6,5,4,8]))
                                          (.hit ![2,7,3,0,5,6,1,8])))))
                                  (.branch 4 7
                                    (.branch 1 7
                                      (.tri 1 4 7) (.hit ![5,7,4,3,0,2,1,8]))
                                    (.branch 1 7
                                      (.branch 6 7
                                        (.tri 1 6 7) (.hit ![5,7,0,3,4,2,6,8]))
                                      (.hit ![5,7,0,3,2,4,1,8])))))
                              (.hit ![2,3,4,0,5,6,1,8]))
                            (.hit ![5,0,6,3,2,4,1,8]))
                          (.hit ![4,1,6,0,3,5,2,8]))
                        (.hit ![4,1,6,2,5,3,0,8])))
                    (.gap ![1,3,5,6,8])))
                (.branch 2 3
                  (.branch 0 5
                    (.branch 5 6
                      (.tri 0 5 6)
                      (.branch 1 6
                        (.branch 2 4
                          (.tri 2 3 4) (.hit ![4,1,6,0,5,3,2,8]))
                        (.gap ![1,3,5,6,8])))
                    (.gap ![0,1,2,5,8]))
                  (.gap ![1,2,3,5,8])))))
          (.branch 2 6
            (.branch 2 3
              (.branch 2 4
                (.tri 2 3 4)
                (.branch 3 6
                  (.tri 2 3 6)
                  (.branch 1 5
                    (.branch 4 5
                      (.tri 1 4 5)
                      (.branch 5 6
                        (.branch 2 5
                          (.tri 2 5 6)
                          (.branch 0 5
                            (.branch 1 6
                              (.tri 1 5 6) (.hit ![3,0,5,1,4,2,6,8]))
                            (.gap ![0,2,4,5,8])))
                        (.hit ![2,4,3,1,6,5,0,8])))
                    (.hit ![5,2,6,3,0,4,1,8]))))
              (.branch 1 5
                (.branch 4 5
                  (.tri 1 4 5)
                  (.branch 5 6
                    (.branch 2 5
                      (.tri 2 5 6) (.hit ![6,1,5,4,2,3,0,8]))
                    (.branch 0 5
                      (.branch 1 6
                        (.branch 2 4
                          (.branch 2 5
                            (.branch 3 6
                              (.branch 1 7
                                (.branch 4 7
                                  (.tri 1 4 7)
                                  (.branch 5 7
                                    (.tri 1 5 7)
                                    (.branch 6 7
                                      (.tri 1 6 7)
                                      (.branch 0 7
                                        (.branch 3 7
                                          (.tri 0 3 7) (.hit ![2,7,4,1,5,6,3,8]))
                                        (.hit ![2,7,4,1,6,5,0,8])))))
                                (.branch 2 7
                                  (.branch 4 7
                                    (.tri 2 4 7)
                                    (.branch 5 7
                                      (.tri 2 5 7)
                                      (.branch 6 7
                                        (.tri 2 6 7)
                                        (.branch 0 7
                                          (.branch 3 7
                                            (.tri 0 3 7) (.hit ![2,7,4,1,5,6,3,8]))
                                          (.hit ![2,7,4,1,6,5,0,8])))))
                                  (.branch 3 7
                                    (.branch 0 7
                                      (.tri 0 3 7) (.hit ![6,7,3,4,1,2,0,8]))
                                    (.branch 0 7
                                      (.branch 5 7
                                        (.tri 0 5 7) (.hit ![6,7,1,4,3,2,5,8]))
                                      (.hit ![6,7,1,4,2,3,0,8])))))
                              (.hit ![2,4,3,1,6,5,0,8]))
                            (.hit ![6,1,5,4,2,3,0,8]))
                          (.hit ![3,0,5,1,4,6,2,8]))
                        (.hit ![3,0,5,2,6,4,1,8]))
                      (.gap ![0,4,5,6,8]))))
                (.hit ![6,2,5,4,1,3,0,8])))
            (.branch 2 4
              (.branch 1 6
                (.branch 2 3
                  (.tri 2 3 4)
                  (.branch 1 5
                    (.branch 4 5
                      (.tri 1 4 5)
                      (.branch 5 6
                        (.tri 1 5 6) (.hit ![3,0,5,1,6,4,2,8])))
                    (.hit ![5,2,4,3,0,6,1,8])))
                (.gap ![0,1,2,6,8]))
              (.gap ![0,2,4,6,8]))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma verified : check yes no certificate = true := by decide +kernel

open scoped Classical

lemma grow {Q : SimpleGraph V} {I : Finset V} {a : V}
    (h : Q.IsIndepSet (I : Set V)) (hn : ∀ b ∈ I, ¬ Q.Adj a b) :
    Q.IsIndepSet (↑(insert a I) : Set V) := by
  rw [isIndepSet_iff, coe_insert, Set.pairwise_insert]
  exact ⟨h, fun b hb _ => ⟨hn b hb, fun e => hn b hb e.symm⟩⟩

lemma triple {Q : SimpleGraph V} (ht : Q.CliqueFree 3) (W : Finset V)
    (hw : W.card = 7) : ∃ I ⊆ W, I.card = 3 ∧ Q.IsIndepSet (I : Set V) := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < W.card by omega)
  let D := W ∩ Q.neighborFinset u
  by_cases hd : 3 ≤ D.card
  · obtain ⟨I,hI,hc⟩ := exists_subset_card_eq hd
    refine ⟨I, fun i hi => (mem_inter.mp (hI hi)).1, hc, ?_⟩
    have hs : (I : Set V) ⊆ Q.neighborSet u :=
      fun _ hi => (Q.mem_neighborFinset _ _).mp (mem_inter.mp (hI hi)).2
    exact (Q.isIndepSet_neighborSet_of_triangleFree ht u).mono hs
  let S := W \ insert u D
  have hs : 3 ≤ S.card := by
    have h := le_card_sdiff (insert u D) W
    have h' := card_insert_le u D
    unfold S
    omega
  have hp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ Q.Adj a b := by
    by_contra! h
    obtain ⟨I,hI,hc⟩ := exists_subset_card_eq hs
    exact ht I ⟨fun _ ha _ hb hne => h _ (hI ha) _ (hI hb) hne, hc⟩
  obtain ⟨a,ha,b,hb,hab,hn⟩ := hp
  have props (x : V) (hx : x ∈ S) : x ∈ W ∧ u ≠ x ∧ ¬ Q.Adj u x := by
    obtain ⟨hw',hn'⟩ := mem_sdiff.mp hx
    exact ⟨hw', fun he => hn' (mem_insert.mpr (.inl he.symm)),
      fun he => hn' (mem_insert.mpr (.inr (mem_inter.mpr
        ⟨hw',(Q.mem_neighborFinset _ _).mpr he⟩)))⟩
  obtain ⟨ha',hua,hna⟩ := props a ha
  obtain ⟨hb',hub,hnb⟩ := props b hb
  refine ⟨{u,a,b}, insert_subset hu (insert_subset ha' (singleton_subset_iff.mpr hb')), card_eq_three.mpr ⟨u,a,b,hua,hub,hab,rfl⟩, ?_⟩
  apply grow
  · apply grow
    · simp [isIndepSet_iff]
    · simpa using hn
  · simpa using And.intro hna hnb

set_option maxHeartbeats 900000 in
lemma order {Q : SimpleGraph V} (ht : Q.CliqueFree 3)
    (hi : ∀ A : Finset V, Q.IsIndepSet (A : Set V) → A.card ≤ 4)
    (y : V) (hy : Q.degree y ≤ 1) :
    ∃ v : V ↪ V, supports yes (fun i j => Q.Adj (v i) (v j)) ∧
      supports no (fun i j => ¬ Q.Adj (v i) (v j)) := by
  have hW : 7 ≤ (univ \ insert y (Q.neighborFinset y)).card := by
    have h0 := card_insert_le y (Q.neighborFinset y)
    rw [card_neighborFinset_eq_degree] at h0
    have h1 := le_card_sdiff (insert y (Q.neighborFinset y)) univ
    rw [card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨W, hW', hw⟩ := exists_subset_card_eq hW
  have hyW : y ∉ W := fun h => (mem_sdiff.mp (hW' h)).2 (mem_insert_self _ _)
  have hN (x : V) (hx : x ∈ W) : ¬ Q.Adj y x := fun e =>
    (mem_sdiff.mp (hW' hx)).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr e))
  have h3 (I : Finset V) (hs : I ⊆ W) (h : Q.IsIndepSet (I : Set V)) : I.card ≤ 3 := by
    have h' := hi _ (grow (a := y) h (fun b hb => hN b (hs hb)))
    rw [card_insert_of_notMem (fun hb => hyW (hs hb))] at h'
    omega
  obtain ⟨I, hs, hI, hind⟩ := triple ht W hw
  let T := W \ I
  have ht4 : T.card = 4 := by
    have h' := card_sdiff_add_card_eq_card hs
    unfold T
    omega
  have edge : ∃ d ∈ T, ∃ e ∈ T, Q.Adj d e := by
    by_contra! h
    have h' := h3 T sdiff_subset (fun d hd e he _ => h d hd e he)
    omega
  obtain ⟨d,hd,e,he,hde⟩ := edge
  have neighbor (a : V) (ha : a ∈ T) : ∃ x ∈ I, Q.Adj a x := by
    by_contra! h
    have h' := h3 (insert a I) (insert_subset (mem_sdiff.mp ha).1 hs) (grow hind h)
    rw [card_insert_of_notMem (mem_sdiff.mp ha).2] at h'
    omega
  obtain ⟨x,hx,hdx⟩ := neighbor d hd
  obtain ⟨b,hb,heb⟩ := neighbor e he
  have hxb : x ≠ b := by
    rintro rfl
    exact ht _ (is3Clique_triple_iff.mpr ⟨hde, hdx, heb⟩)
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,b} : Finset V).card < I.card by simp [hxb,hI])
  have hrs : (T \ {d,e}).card = 2 := by
    have h' := card_sdiff_add_card_eq_card (show ({d,e} : Finset V) ⊆ T from insert_subset hd (singleton_subset_iff.mpr he))
    simp [hde.ne] at h'
    omega
  obtain ⟨r,s,hrs,hset⟩ := card_eq_two.mp hrs
  have hr : r ∈ T \ {d,e} := by simp [hset]
  have hss : s ∈ T \ {d,e} := by simp [hset]
  obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert y W).card < (univ : Finset V).card by simp [hyW,hw,V])
  have hrT := (mem_sdiff.mp hr).1
  have hsT := (mem_sdiff.mp hss).1
  have hdW := (mem_sdiff.mp hd).1
  have heW := (mem_sdiff.mp he).1
  have hrW := (mem_sdiff.mp hrT).1
  have hsW := (mem_sdiff.mp hsT).1
  have hxW := hs hx
  have hbW := hs hb
  have hzW := hs hz
  have hdx' := (mem_sdiff.mp hd).2
  have heb' := (mem_sdiff.mp he).2
  have hr' := (mem_sdiff.mp hrT).2
  have hss' := (mem_sdiff.mp hsT).2
  have hn1 := (mem_sdiff.mp hr).2
  have hn2 := (mem_sdiff.mp hss).2
  have nde := hde.ne
  let L := [x,b,z,d,e,r,s,q,y]
  have hn : L.Nodup := by
    simp only [L,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
    simp only [mem_insert,mem_singleton] at hz' hn1 hn2 hq
    grind
  let v : V ↪ V := ⟨L.get,List.nodup_iff_injective_get.mp hn⟩
  have hzero (R : V → V → Prop) : supports 0 R := by
    intro i j hij
    simp at hij
  refine ⟨v, ?_, ?_⟩
  · unfold yes
    apply extend
    · apply extend
      · apply extend
        · exact hzero _
        · exact hdx.symm
        · exact hdx
      · exact heb.symm
      · exact heb
    · exact hde
    · exact hde.symm
  · have hix : ¬ Q.Adj x b := hind hx hb hxb
    have hiz : ¬ Q.Adj x z := hind hx hz (fun h => hz' (by simp [h]))
    have hib : ¬ Q.Adj b z := hind hb hz (fun h => hz' (by simp [h]))
    unfold no
    repeat' apply extend
    all_goals first
      | exact hzero _
      | exact hix
      | exact hiz
      | exact hib
      | exact hN _ hxW
      | exact hN _ hbW
      | exact hN _ hzW
      | exact hN _ hdW
      | exact hN _ heW
      | exact hN _ hrW
      | exact hN _ hsW
      | exact fun h => hix h.symm
      | exact fun h => hiz h.symm
      | exact fun h => hib h.symm
      | exact fun h => hN _ hxW h.symm
      | exact fun h => hN _ hbW h.symm
      | exact fun h => hN _ hzW h.symm
      | exact fun h => hN _ hdW h.symm
      | exact fun h => hN _ heW h.symm
      | exact fun h => hN _ hrW h.symm
      | exact fun h => hN _ hsW h.symm

end NineVertex

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro Q ht hi y hy
  obtain ⟨v, hv, hn⟩ := NineVertex.order ht hi y hy
  exact NineVertex.sound ht hi v _ _ _ hv hn NineVertex.verified
