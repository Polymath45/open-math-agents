import Mathlib

/-!
# Exact costs in the four bands up to n = 5c−4

The problem is the single-bridge, single-torch problem of Thang Pang Ern
and Gerard Sayson, "Some Generalizations of the Bridge and Torch Problem",
Journal of Integer Sequences 29 (2026), Article 26.5.6, p. 16 after Example 23.
https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.pdf

The n people have crossing times 1,...,n. Every trip transports a nonempty
subset of at most c people together with the torch. Its duration is the maximum
of their times. The goal is to move all people to the other bank in minimum
total time, allowing arbitrary legal return trips.

This addresses the first question of Uchral Nyam-Osor and Claude,
"The bridge and torch problem with crossing times 1, 2, ..., n:
a closed formula for every bridge capacity", 18 October 2026 draft,
"Remarks and open questions", item 1.
https://github.com/gameruchral71-ctrl/bridge-torch/blob/ace2ace96c8b9e8e5ad85c5d1fc32946af6c8112/paper/main.tex

For c < n ≤ 5c−4 put k = 1 + floor((n−2)/(c−1)). Then
T(c,n) = kn − c k(k−1)/2 + d(k), with d(2),...,d(5) = 2,5,8,12.
The main theorem is BridgeTorch.below_threshold.
-/

namespace BridgeTorch
open Finset

abbrev Group := Finset ℕ

def people (n : ℕ) : Group := Ioc 0 n

def time (A : Group) : ℕ := A.sup id

def legal (c : ℕ) (A : Group) : Prop := A.Nonempty ∧ A.card ≤ c

/-- A schedule starts with the torch on the left and exactly S on that bank.
The right bank is U ∖ S, where U is the fixed set of all people. An unfinished
trip A is followed by a return B from the right bank, restoring the torch to
the left. The last trip sends everyone remaining. -/
inductive Schedule (c : ℕ) (U : Group) : Group → ℕ → Prop
  | last {S : Group} (hs : S ⊆ U) (h : legal c S) : Schedule c U S (time S)
  | step {S A B : Group} {t : ℕ} (hs : S ⊆ U)
      (ha : A ⊆ S) (fa : legal c A) (hb : B ⊆ U \ (S \ A)) (fb : legal c B)
      (tail : Schedule c U ((S \ A) ∪ B) t) :
      Schedule c U S (time A + time B + t)

/-- Minimum total crossing time. Existence for positive n is proved below. -/
noncomputable def T (c n : ℕ) : ℕ :=
  sInf {t | Schedule c (people n) (people n) t}

variable {c n M : ℕ} {A U V S : Group} {t : ℕ}

theorem time_le (h : ∀ i ∈ A, i ≤ M) : time A ≤ M := Finset.sup_le h

theorem member_le {i : ℕ} (h : i ∈ A) : i ≤ time A :=
  le_sup (f := id) h

theorem people_mono {a b : ℕ} (hab : a ≤ b) : people a ⊆ people b := by
  intro i hi
  simp only [people,mem_Ioc] at *
  omega

theorem lift_schedule (h : Schedule c U S t) (hu : U ⊆ V) :
    Schedule c V S t := by
  induction h with
  | last hs h => exact .last (hs.trans hu) h
  | step hs ha fa hb fb _ ih =>
    refine .step (hs.trans hu) ha fa ?_ fb ih
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (hb hi)
    exact mem_sdiff.mpr ⟨hu h1,h2⟩

theorem feasible (hc : 2 ≤ c) (hn : 1 ≤ n) :
    ∃ t, Schedule c (people n) (people n) t := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : people 1 = {1} := by ext i; simp [people]
    exact ⟨_,.last (by rfl) (by rw [e]; simp [legal]; omega)⟩
  | succ k hk ih =>
    obtain ⟨t, ht⟩ := ih
    have eq : (people (k+1) \ {1,k+1}) ∪ {1} = people k := by
      ext i
      simp only [people,mem_union,mem_sdiff,mem_Ioc,mem_insert,mem_singleton]
      omega
    refine ⟨_, .step (A:={1,k+1}) (B:={1}) (t:=t) (by rfl) ?_ ?_ ?_ ?_ ?_⟩
    · intro i hi
      simp only [people,mem_insert,mem_singleton,mem_Ioc] at hi ⊢
      omega
    · refine ⟨by simp, (card_insert_le _ _).trans ?_⟩
      rw [card_singleton]
      omega
    · simp [people]
    · simp [legal]; omega
    · rw [eq]
      exact lift_schedule ht (people_mono (by omega))

theorem optimal (hc : 2 ≤ c) (hn : 1 ≤ n) :
    Schedule c (people n) (people n) (T c n) :=
  Nat.sInf_mem (show {t | Schedule c (people n) (people n) t}.Nonempty from feasible hc hn)

theorem T_le (h : Schedule c (people n) (people n) t) : T c n ≤ t :=
  Nat.sInf_le (s := {t | Schedule c (people n) (people n) t}) h

end BridgeTorch

/-! ## Counting slow travellers together with a chosen prefix of fast runners

The time of every return is charged as usual. A short return of duration at
most h additionally contributes at least one person to the prefix 1 through h.
We count these people along with the slow travellers of label above q.
-/
namespace BridgeTorch

open Finset

/-- Count the travellers whose label is at most h or above q. -/
def watch (q h : ℕ) (S : Group) := (S.filter (fun i => i ≤ h ∨ q < i)).card

def quick (R : List ℕ) (h : ℕ) := (R.map fun i => if i ≤ h then 1 else 0).sum

variable {c n t q h : ℕ} {S A B : Group}

theorem watch_full (q h n : ℕ) : n + min h q ≤ q + watch q h (people n) := by
  have sub : people n ⊆ (people n).filter (fun i => i ≤ h ∨ q < i) ∪ Ioc h q := by
    intro i hi
    simp only [mem_union,mem_filter,mem_Ioc]
    exact or_iff_not_imp_left.mpr fun he => by
      have : ¬ (i ≤ h ∨ q < i) := fun h' => he ⟨hi,h'⟩
      omega
  have hh := (card_le_card sub).trans (card_union_le _ _)
  rw [show (people n).card = n by simp [people],Nat.card_Ioc] at hh
  unfold watch
  omega

theorem watch_depart (ha : A ⊆ people n) (fa : legal c A) (q h : ℕ) :
    watch q h A ≤ if time A ≤ q then min (min h q) c else c := by
  unfold watch
  have cap := (card_filter_le A (fun i => i ≤ h ∨ q < i)).trans fa.2
  split
  · rename_i hq
    apply le_min _ cap
    have sub : A.filter (fun i => i ≤ h ∨ q < i) ⊆ people (min h q) := by
      intro i hi
      obtain ⟨hi,heg⟩ := mem_filter.mp hi
      have hl := (mem_Ioc.mp (ha hi)).1
      have hu := member_le hi
      exact mem_Ioc.mpr ⟨hl,by omega⟩
    simpa [people] using card_le_card sub
  · exact cap

theorem watch_return (fb : legal c B) (q h : ℕ) :
    (if time B ≤ h then 1 else 0) ≤ watch q h B := by
  split
  · rename_i hs
    obtain ⟨i,hi⟩ := fb.1
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,Or.inl ((member_le hi).trans hs)⟩⟩
  · exact Nat.zero_le _

theorem watch_union (hdis : Disjoint A B) (q h : ℕ) :
    watch q h (A ∪ B) = watch q h A + watch q h B := by
  unfold watch
  rw [filter_union]
  apply card_union_of_disjoint
  exact hdis.mono (filter_subset _ _) (filter_subset _ _)

theorem trip_pos (hs : S ⊆ people n) (hl : legal c S) : 0 < time S := by
  obtain ⟨i,hi⟩ := hl.1
  exact ((mem_Ioc.mp (hs hi)).1).trans_le (member_le hi)

/-- F and R are the lists of forward and return durations of a legal schedule.
The final bound is simultaneous for every choice of q and h. -/
theorem trip_totals (sch : Schedule c (people n) S t) :
    ∃ F R : List ℕ, F.length = R.length + 1 ∧ F.sum + R.sum = t ∧
      (∀ i ∈ F, 0 < i) ∧ (∀ i ∈ R, 0 < i) ∧
      S.card + R.length ≤ F.length*c ∧
      ∀ q h, watch q h S + quick R h ≤
        (F.map fun i => if i ≤ q then min (min h q) c else c).sum := by
  induction sch with
  | @last S hs hl =>
    refine ⟨[time S],[],rfl,by simp,?_,by simp,?_,fun q h => ?_⟩
    · simpa using trip_pos hs hl
    · simpa using hl.2
    · simpa [quick] using watch_depart hs hl q h
  | @step S A B t hs ha fa hb fb _ ih =>
    obtain ⟨F,R,hlen,ht,hF,hR,hcap,hwatch⟩ := ih
    have d : Disjoint (S \ A) B :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx)
    have h1 := trip_pos (ha.trans hs) fa
    have h2 := trip_pos (hb.trans sdiff_subset) fb
    refine ⟨time A :: F, time B :: R,by simp [hlen],?_,?_,?_,?_,fun q h => ?_⟩
    · simp only [List.sum_cons]
      omega
    · simpa using And.intro h1 hF
    · simpa using And.intro h2 hR
    · rw [card_union_of_disjoint d] at hcap
      have cA := fa.2
      have cB := card_pos.mpr fb.1
      have hs' := card_sdiff_add_card_eq_card ha
      rw [List.length_cons,List.length_cons,add_mul,one_mul]
      omega
    · have htail := hwatch q h
      rw [watch_union d] at htail
      have hdepart := watch_depart (ha.trans hs) fa q h
      have hreturn := watch_return fb q h
      have hbalance : watch q h S = watch q h (S \ A) + watch q h A := by
        have he := watch_union (show Disjoint (S \ A) A from sdiff_disjoint) q h
        rwa [sdiff_union_of_subset ha] at he
      unfold quick at *
      simp only [List.map_cons,List.sum_cons]
      omega

end BridgeTorch

namespace BridgeTorch
open Finset

/-- Each return of time i contributes one to each quick count of threshold
at least i. This compensates exactly for costs below the chosen floor. -/
theorem quick_bound (R : List ℕ) (hp : ∀ i ∈ R, 0 < i) :
    2*R.length ≤ R.sum + quick R 1 ∧
    3*R.length ≤ R.sum + quick R 1 + quick R 2 ∧
    4*R.length ≤ R.sum + quick R 1 + quick R 2 + quick R 3 := by
  induction R with
  | nil => simp
  | cons i R ih =>
    have hi := hp i (by simp)
    have hb := ih (fun j hj => hp j (by simp [hj]))
    unfold quick at *
    simp only [List.sum_cons,List.length_cons,List.map_cons]
    split_ifs <;> omega

/-- For the last few groups of the first k, count increasingly long prefixes
of runners. Use thresholds 1,2,3 exactly when k = m = 5, thresholds 1,2 in
the middle cases and threshold 1 when k = 2. -/
theorem charge {m c n k : ℕ} {M : ℕ → ℕ} {R : List ℕ}
    (h2 : 2 ≤ k) (h5 : k ≤ 5) (hkm : k ≤ m)
    (hm : m = R.length+1) (hr : ∀ i ∈ R, 0 < i)
    (hb : ∀ s < k, ∀ h, n + quick R h ≤ M s + s*c + (m-s-1)*h) :
    k*n + [0,0,2,5,8,12][k]! ≤
      (∑ s ∈ range k, M s) + (m-k) + R.sum + k*(k-1)/2*c := by
  obtain ⟨h2r,h3r,h4r⟩ := quick_bound R hr
  interval_cases k
  · have h0 := hb 0 (by decide) 0
    have h1 := hb 1 (by decide) 1
    norm_num [sum_range_succ] at h0 h1 ⊢
    omega
  · have h0 := hb 0 (by decide) 0
    have h1 := hb 1 (by decide) 1
    have h2' := hb 2 (by decide) 2
    norm_num [sum_range_succ] at h0 h1 h2' ⊢
    omega
  · have h0 := hb 0 (by decide) 0
    have h1 := hb 1 (by decide) 0
    have h2' := hb 2 (by decide) 1
    have h3 := hb 3 (by decide) 2
    norm_num [sum_range_succ] at h0 h1 h2' h3 ⊢
    omega
  · have h0 := hb 0 (by decide) 0
    have h1 := hb 1 (by decide) 0
    by_cases he : m = 5
    · have h2' := hb 2 (by decide) 1
      have h3 := hb 3 (by decide) 2
      have h4 := hb 4 (by decide) 3
      norm_num [sum_range_succ] at h0 h1 h2' h3 h4 ⊢
      omega
    · have h2' := hb 2 (by decide) 0
      have h3 := hb 3 (by decide) 1
      have h4 := hb 4 (by decide) 2
      norm_num [sum_range_succ] at h0 h1 h2' h3 h4 ⊢
      omega

end BridgeTorch

namespace BridgeTorch

/-- Remove a maximum at each step. After s removals every remaining
entry costs at most h under the capped charge. The removed entries
cost at most c, including those tied with the new maximum. -/
theorem sort_cost (F : List ℕ) (hp : ∀ i ∈ F, 0 < i) :
    ∃ M : ℕ → ℕ,
      (∀ s, s < F.length → ∀ c h : ℕ,
        (F.map (fun i : ℕ => if i ≤ M s then min h c else c)).sum ≤ s*c + (F.length-s)*h) ∧
      ∀ k, k ≤ F.length → (∑ s ∈ Finset.range k, M s) + (F.length-k) ≤ F.sum := by
  induction he : F.length generalizing F with
  | zero =>
    have hz := List.length_eq_zero_iff.mp he
    subst F
    exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    have hne : F ≠ [] := by intro h; simp [h] at he
    let m := F.max hne
    have hm : m ∈ F := List.max_mem hne
    have hmax : ∀ i ∈ F, i ≤ m := fun _ hi => List.le_max_of_mem hi
    have hperm := List.perm_cons_erase hm
    have hsum : F.sum = m + (F.erase m).sum := by rw [hperm.sum_eq, List.sum_cons]
    have hlen : (F.erase m).length = n := by rw [List.length_erase_of_mem hm, he]; rfl
    obtain ⟨N, hN, hcost⟩ := ih (F.erase m) (fun i hi => hp i (List.mem_of_mem_erase hi)) hlen
    let M : ℕ → ℕ
      | 0 => m
      | s+1 => N s
    refine ⟨M, ?_, ?_⟩
    · intro s hs c h
      cases s with
      | zero =>
        change (F.map (fun i : ℕ => if i ≤ m then min h c else c)).sum ≤ _
        have em : F.map (fun i : ℕ => if i ≤ m then min h c else c) = F.map (fun _ : ℕ => min h c) :=
          by
            apply List.map_congr_left
            intro i hi
            rw [if_pos (show i ≤ m from hmax i hi)]
        rw [em, List.map_const', List.sum_replicate, smul_eq_mul, he, zero_mul, zero_add,
          Nat.sub_zero]
        exact Nat.mul_le_mul_left _ (min_le_left _ _)
      | succ s =>
        have hv := hN s (by omega) c h
        have hb : (if m ≤ N s then min h c else c) ≤ c := by split <;> omega
        rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.succ_sub_succ_eq_sub]
        change (if m ≤ N s then min h c else c) +
          ((F.erase m).map (fun i : ℕ => if i ≤ N s then min h c else c)).sum ≤ _
        omega
    · intro k hk
      rw [hsum]
      cases k with
      | zero =>
        have hl := hcost 0 (Nat.zero_le _)
        have hm' := hp m hm
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero] at hl ⊢
        omega
      | succ k =>
        rw [Finset.sum_range_succ', Nat.succ_sub_succ_eq_sub]
        change (∑ s ∈ Finset.range k, N s) + m + (n-k) ≤ m + (F.erase m).sum
        have ht := hcost k (by omega)
        omega

end BridgeTorch

namespace BridgeTorch
open Finset

/-- At least k forward trips are necessary once the first k−1 trips
cannot accommodate all travellers and the requisite returns. -/
theorem need_trips {n m r c k : ℕ} (_hc : 2 ≤ c) (hlo : (k-1)*(c-1)+2 ≤ n)
    (hm : m = r+1) (hcap : n+r ≤ m*c) : k ≤ m := by
  by_contra! h
  have hs := Nat.mul_le_mul_right (c-1) (show m ≤ k-1 by omega)
  rw [Nat.mul_sub,Nat.mul_one] at hs
  omega

/-- This lower bound requires only the lower endpoint of the band.
The return groups are unrestricted. -/
theorem below_lower {c k n : ℕ} (hc : 2 ≤ c) (hk : 2 ≤ k) (hk' : k ≤ 5)
    (hlo : (k-1)*(c-1)+2 ≤ n) :
    k*n + [0,0,2,5,8,12][k]! ≤ T c n + k*(k-1)/2*c := by
  obtain ⟨F,R,hlen,ht,hF,hR,hcap,hwatch⟩ := trip_totals (optimal (n:=n) hc (by omega))
  rw [show (people n).card = n by simp [people]] at hcap
  have hkm := need_trips hc hlo hlen hcap
  obtain ⟨M,hM,hcost⟩ := sort_cost F hF
  have hb (s : ℕ) (hs : s < k) (h : ℕ) :
      n + quick R h ≤ M s + s*c + (F.length-s-1)*h := by
    have ha := (hwatch (M s) h).trans (hM s (hs.trans_le hkm) c (min h (M s)))
    have h0 := watch_full (M s) h n
    have h1 := Nat.mul_le_mul_left (F.length-s-1) (min_le_left h (M s))
    have h2 : (F.length-s) * min h (M s) =
        (F.length-s-1)*min h (M s) + min h (M s) := by
      rw [← Nat.succ_mul, show (F.length-s-1).succ = F.length-s by omega]
    omega
  apply (charge hk hk' hkm hlen hR hb).trans
  have := hcost k hkm
  omega

#print axioms below_lower

end BridgeTorch

namespace BridgeTorch
open Finset

private def Route (c n : ℕ) (S : Group) (b : ℕ) : Prop :=
  ∃ t, Schedule c (people n) S t ∧ t ≤ b

private theorem Route.step {c n b a t : ℕ} {S A : Group}
    (hs : S ⊆ people n) (ha : A ⊆ S) (hla : legal c A)
    (hb : b ∈ people n \ (S \ A)) (hc : 2 ≤ c)
    (hta : ∀ i ∈ A, i ≤ a) (tail : Route c n ((S \ A) ∪ {b}) t) :
    Route c n S (a+b+t) := by
  obtain ⟨v, hv, hvt⟩ := tail
  refine ⟨_, .step hs ha hla (singleton_subset_iff.mpr hb) (by simp [legal]; omega) hv, ?_⟩
  exact Nat.add_le_add (Nat.add_le_add (time_le hta) (by simp [time])) hvt

private theorem Route.bound {c n b : ℕ} (h : Route c n (people n) b) : T c n ≤ b := by
  obtain ⟨_, hs, ht⟩ := h
  exact (T_le hs).trans ht

/-- Two fast travellers and the block a+1,...,m are on the left. -/
private def wing (a m : ℕ) : Group := people 2 ∪ Ioc a m

private theorem wing_two {m : ℕ} (hm : 2 ≤ m) : wing 2 m = people m := by
  ext i
  simp only [wing, people, mem_union, mem_Ioc]
  omega

private theorem wing_last {c n a m : ℕ} (hc : 2 ≤ c) (ha : 2 ≤ a) (hm : a ≤ m)
    (hcap : m ≤ a+c-2) (hu : m ≤ n) : Route c n (wing a m) m := by
  have hw : wing a m ⊆ people m := by
    intro i hi
    simp only [wing, people, mem_union, mem_Ioc] at hi ⊢
    omega
  refine ⟨_, .last (hw.trans (people_mono hu)) ?_, time_le fun i hi => (mem_Ioc.mp (hw hi)).2⟩
  refine ⟨⟨1,by simp [wing,people]⟩, (card_union_le _ _).trans ?_⟩
  simp only [people, Nat.card_Ioc]
  omega

/-- Send the c-1 slowest with traveller 1, who then returns. -/
private theorem sweep {c n a m r t : ℕ} (hc : 2 ≤ c) (ha : 2 ≤ a) (hr : a ≤ r)
    (hm : m = r+(c-1)) (hu : m ≤ n) (tail : Route c n (wing a r) t) :
    Route c n (wing a m) (m+1+t) := by
  let A : Group := insert 1 (Ioc r m)
  have hrest : (wing a m \ A) ∪ {1} = wing a r := by
    ext i
    simp only [A, wing, people, mem_union, mem_sdiff, mem_Ioc, mem_insert, mem_singleton]
    omega
  refine Route.step (A:=A) ?_ ?_ ?_ ?_ hc ?_ (hrest.symm ▸ tail)
  · intro i hi
    simp only [wing, people, mem_union, mem_Ioc] at hi ⊢
    omega
  · intro i hi
    simp only [A, wing, people, mem_union, mem_Ioc, mem_insert] at hi ⊢
    omega
  · refine ⟨⟨1, mem_insert_self ..⟩, (card_insert_le _ _).trans ?_⟩
    rw [Nat.card_Ioc]
    omega
  · simp [people, A]; omega
  · intro i hi
    simp only [A, mem_insert, mem_Ioc] at hi
    omega

/-- First send 1 through a and bring back 1. Then the slowest c cross
together and 2 returns. This leaves precisely the wing at height n-c. -/
private theorem start_pair {c n a t : ℕ} (hc : 2 ≤ c) (ha : 2 ≤ a) (hac : a ≤ c)
    (hgap : a+c ≤ n) (tail : Route c n (wing a (n-c)) t) :
    Route c n (people n) (a+1+(n+2+t)) := by
  let S := (people n \ people a) ∪ {1}
  let A := Ioc (n-c) n
  have hrest : (S \ A) ∪ {2} = wing a (n-c) := by
    ext i
    simp only [S, A, wing, people, mem_union, mem_sdiff, mem_Ioc, mem_singleton]
    omega
  have hS : S ⊆ people n := by
    intro i hi
    simp only [S, people, mem_union, mem_sdiff, mem_Ioc, mem_singleton] at hi ⊢
    omega
  refine Route.step (A:=people a) (by rfl) (people_mono (by omega)) ?_ ?_ hc
    (fun i hi => (mem_Ioc.mp hi).2) ?_
  · exact ⟨⟨1, by simp [people]; omega⟩, by simpa [people] using hac⟩
  · simp [people]; omega
  · refine Route.step (A:=A) hS ?_ ?_ ?_ hc (fun i hi => (mem_Ioc.mp hi).2) (hrest.symm ▸ tail)
    · intro i hi
      simp only [A, people, mem_union, mem_sdiff, mem_Ioc, mem_singleton] at hi ⊢
      omega
    · refine ⟨⟨n, mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩, ?_⟩
      rw [show A = Ioc (n-c) n from rfl, Nat.card_Ioc]
      omega
    · simp [A, people]; omega

/-- Explicit schedules in the four bands below the large-n threshold. -/
theorem below_upper {c k n : ℕ} (hc : 2 ≤ c) (hk : 2 ≤ k) (hk' : k ≤ 5)
    (hlo : (k-1)*(c-1)+2 ≤ n) (hhi : n ≤ k*(c-1)+1) :
    T c n + k*(k-1)/2*c ≤ k*n + [0,0,2,5,8,12][k]! := by
  interval_cases k <;> norm_num at hlo hhi ⊢
  · let a := n-(c-1)
    have h0 := wing_last (n:=n) (a:=2) (m:=a) hc le_rfl (by omega) (by omega) (by omega)
    have h1 := sweep (m:=n) hc le_rfl (by omega) (by omega) le_rfl h0
    rw [wing_two (by omega)] at h1
    have := h1.bound
    omega
  · let a := n-2*(c-1)
    have h0 := wing_last (n:=n) (a:=2) (m:=a) hc le_rfl (by omega) (by omega) (by omega)
    have h1 := sweep (m:=n-(c-1)) hc le_rfl (by omega) (by omega) (by omega) h0
    have h2 := sweep (m:=n) hc le_rfl (by omega) (by omega) le_rfl h1
    rw [wing_two (by omega)] at h2
    have := h2.bound
    omega
  · let a := n-3*(c-1)
    have h0 := wing_last (n:=n) (a:=a) (m:=a+c-2) hc (by omega) (by omega) le_rfl (by omega)
    have h1 := sweep (m:=n-c) hc (by omega) (by omega) (by omega) (by omega) h0
    have := (start_pair hc (by omega) (by omega) (by omega) h1).bound
    omega
  · let a := n-4*(c-1)
    have h0 := wing_last (n:=n) (a:=a) (m:=a+c-2) hc (by omega) (by omega) le_rfl (by omega)
    have h1 := sweep (m:=n-c-(c-1)) hc (by omega) (by omega) (by omega) (by omega) h0
    have h2 := sweep (m:=n-c) hc (by omega) (by omega) (by omega) (by omega) h1
    have := (start_pair hc (by omega) (by omega) (by omega) h2).bound
    omega

end BridgeTorch

namespace BridgeTorch

/-- Exact cost on each of the first four bands after a single trip
ceases to be possible. The formulas continue through 5c−4. -/
theorem below_band {c k n : ℕ} (hc : 2 ≤ c) (hk : 2 ≤ k) (hk' : k ≤ 5)
    (hlo : (k-1)*(c-1)+2 ≤ n) (hhi : n ≤ k*(c-1)+1) :
    T c n + k*(k-1)/2*c = k*n + [0,0,2,5,8,12][k]! :=
  le_antisymm (below_upper hc hk hk' hlo hhi) (below_lower hc hk hk' hlo)

/-- A closed description of the optimum when c < n ≤ 5c−4.
The band index is the smallest possible number of forward trips. -/
theorem below_threshold {c n : ℕ} (hc : 2 ≤ c) (hcn : c < n) (hn : n ≤ 5*c-4) :
    let k := (n-2)/(c-1)+1
    T c n = k*n + [0,0,2,5,8,12][k]! - k*(k-1)/2*c := by
  let k := (n-2)/(c-1)+1
  have hp : 0 < c-1 := by omega
  have h2 : 2 ≤ k := by
    have := (Nat.le_div_iff_mul_le hp).mpr (show 1*(c-1) ≤ n-2 by omega)
    omega
  have h5 : k ≤ 5 := by
    have := (Nat.div_lt_iff_lt_mul hp).mpr (show n-2 < 5*(c-1) by omega)
    omega
  have lo : (k-1)*(c-1)+2 ≤ n := by
    unfold k
    rw [Nat.add_sub_cancel]
    have := Nat.div_mul_le_self (n-2) (c-1)
    omega
  have hi : n ≤ k*(c-1)+1 := by
    have := (Nat.div_lt_iff_lt_mul hp).mp (show (n-2)/(c-1) < k by omega)
    omega
  exact Nat.eq_sub_of_add_eq (below_band hc h2 h5 lo hi)

#print axioms below_band
#print axioms below_threshold

end BridgeTorch
