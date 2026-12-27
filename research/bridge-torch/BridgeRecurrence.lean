import Mathlib

/-!
# Bridge and torch with arbitrary increasing integer crossing times

Let T(f,c,n) be the minimum cost for the first n travellers, with one
torch, capacity c and time f(i) for traveller i. All admissible group
returns are allowed. For 2 ≤ r ≤ c, put
  W(r) = f(r) + ∑_{i=1}^r f(i).
Choose any k minimizing W(r)/(r-1). Then, for every sufficiently large n,
  T(f,c,n+c(k-1)) = T(f,c,n) + W(k) + ∑_{j=1}^{k-1} f(n+cj).

The theorem ConvexTorch.arbitrary_times needs only strict increase.
ConvexTorch.exists_recurrence includes existence of the minimizer.
The first section separately constructs additive weights for increasing
convex times under a condition on the first three values, as requested
in the second open question of Nyam-Osor's bridge and torch note.
The last sections give exact recurrences for all population sizes.
ConvexTorch.squares_all applies for n ≥ min(c,4), with an increment
of (n+c)^2 + 9. ConvexTorch.twos_all applies for n ≥ min(c,3), with
an increment of 2^(n+c) + 10 except at n = c+1 with c ≥ 3, where
the increment is 2^(n+c) + 8. ConvexTorch.power_all and
ConvexTorch.exponential_all cover degrees and bases at least three.
The executable functions powerCost and exponentialCost are certified
by theorems powerCost_optimal and exponentialCost_optimal. Each result
asserts both the existence of a schedule with the computed cost and
minimality over every legal schedule. No effective threshold is claimed
for the general recurrence with arbitrary times.
-/

/-!
# Convex bridge crossing times

Uchral Nyam-Osor and Claude, "The bridge and torch problem with crossing
times 1, 2, ..., n: a closed formula for every bridge capacity" (2026 draft)
ask in the final section, "Remarks and open questions", for analogues of
their dual weights when crossing times are squares or powers of two.
https://github.com/gameruchral71-ctrl/bridge-torch/blob/ace2ace96c8b9e8e5ad85c5d1fc32946af6c8112/paper/main.tex

Here we construct integer-scaled dual weights and prove an exact eventual
recurrence for a class of sequences containing both examples. The elementary
lower bound applies to arbitrary return groups. No effective threshold for
the recurrence is asserted.

Travellers are labelled by the positive integers. Traveller i takes f i units
of time to cross. Everyone starts on the left bank with the single torch.
Each trip carries the torch, and a nonempty group of at most c people crosses
at the speed of the slowest member. The objective is to get everyone to
the right bank in minimum total time.
-/

namespace ConvexTorch

open Finset

/-- Positive crossing times on indices 1,2,... are strictly increasing
with nondecreasing first differences. The final condition makes two
runners efficient enough to sustain the lower-bound prices. -/
structure Good (f : ℕ → ℕ) : Prop where
  inc : StrictMono f
  convex : ∀ i, f (i+1) + f (i+1) ≤ f i + f (i+2)
  fast : 3*f 2 + f 1 ≤ 2*f 3

def fee (f : ℕ → ℕ) := f 1 + 2*f 2

abbrev Party := Finset ℕ

def people (n : ℕ) : Party := Ioc 0 n

def top (A : Party) : ℕ := A.sup id

def legal (c : ℕ) (A : Party) : Prop := A.Nonempty ∧ A.card ≤ c

/-- The state starts with S on the left and U ∖ S on the right, with the
torch on the left. At the last step all of S crosses. At all earlier steps
the outgoing trip A is followed by a return B from the new right bank. -/
inductive Schedule (f : ℕ → ℕ) (c : ℕ) (U : Party) : Party → ℕ → Prop
  | last {S : Party} (hs : S ⊆ U) (h : legal c S) : Schedule f c U S (f (top S))
  | step {S A B : Party} {t : ℕ} (hs : S ⊆ U)
      (ha : A ⊆ S) (fa : legal c A) (hb : B ⊆ U \ (S \ A)) (fb : legal c B)
      (tail : Schedule f c U ((S \ A) ∪ B) t) :
      Schedule f c U S (f (top A) + f (top B) + t)

/-- The minimum total crossing time, attained whenever n is positive
and the capacity is at least two. -/
noncomputable def T (f : ℕ → ℕ) (c n : ℕ) : ℕ :=
  sInf {t | Schedule f c (people n) (people n) t}

variable {f : ℕ → ℕ} {c n M : ℕ} {A U V S : Party} {t : ℕ}

theorem top_le (h : ∀ i ∈ A, i ≤ M) : top A ≤ M := Finset.sup_le h

theorem member_le {i : ℕ} (h : i ∈ A) : i ≤ top A :=
  le_sup (f := id) h

theorem duration (hf : Good f) (h : A.Nonempty) : A.sup f = f (top A) := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image A id h
  have eq : top A = i := le_antisymm (top_le hmax) (member_le hi)
  rw [eq]
  exact le_antisymm (Finset.sup_le (fun j hj => hf.inc.monotone (hmax j hj))) (le_sup hi)

theorem people_mono {a b : ℕ} (hab : a ≤ b) : people a ⊆ people b := by
  intro i hi
  simp only [people,mem_Ioc] at *
  omega

theorem lift_schedule (h : Schedule f c U S t) (hu : U ⊆ V) :
    Schedule f c V S t := by
  induction h with
  | last hs h => exact .last (hs.trans hu) h
  | step hs ha fa hb fb _ ih =>
    refine .step (hs.trans hu) ha fa ?_ fb ih
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (hb hi)
    exact mem_sdiff.mpr ⟨hu h1,h2⟩

theorem feasible (hc : 2 ≤ c) (hn : 1 ≤ n) :
    ∃ t, Schedule f c (people n) (people n) t := by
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
    Schedule f c (people n) (people n) (T f c n) :=
  Nat.sInf_mem (show {t | Schedule f c (people n) (people n) t}.Nonempty from feasible hc hn)

theorem T_le (h : Schedule f c (people n) (people n) t) : T f c n ≤ t :=
  Nat.sInf_le (s := {t | Schedule f c (people n) (people n) t}) h


/-! ## Monotone weights for full groups of slow travellers

The auxiliary weights start with a constant block of size c. Shifting the
window of c people one step changes the required total by the scaled first
difference. This determines the remaining weights. -/

def auxiliary (f : ℕ → ℕ) (c i : ℕ) : ℕ :=
  if _ : 0 < c ∧ c < i then
    auxiliary f c (i-c) + c*(f i - f (i-1))
  else f c + fee f
termination_by i
decreasing_by omega

theorem aux_first {i : ℕ} (hi : i ≤ c) :
    auxiliary f c i = f c + fee f := by
  rw [auxiliary, dif_neg (by omega)]

theorem aux_next {i : ℕ} (hc : 2 ≤ c) (hi : c < i) :
    auxiliary f c i = auxiliary f c (i-c) + c*(f i - f (i-1)) := by
  rw [auxiliary, dif_pos (by omega)]

theorem aux_big (hf : Good f) (hc : 2 ≤ c) (i : ℕ) :
    i ≤ auxiliary f c i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i ≤ c
    · rw [aux_first hi]
      exact (hi.trans (hf.inc.id_le c)).trans (Nat.le_add_right _ _)
    rw [aux_next hc (by omega)]
    have hl := ih (i-c) (by omega)
    have hs := hf.inc (show i-1 < i by omega)
    have hq := Nat.mul_le_mul_left c (show 1 ≤ f i - f (i-1) by omega)
    omega

theorem aux_mono (hf : Good f) (hc : 2 ≤ c) : Monotone (auxiliary f c) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_trichotomy i c with hi | rfl | hi
    · rw [aux_first hi.le,aux_first hi]
    · rw [aux_next hc (show i < i+1 by omega),aux_first (show i+1-i ≤ i by omega),aux_first le_rfl]
      exact Nat.le_add_right _ _
    · rw [aux_next hc hi,aux_next hc (show c < i+1 by omega)]
      rw [show i+1-c=i-c+1 by omega]
      refine Nat.add_le_add (ih _ (by omega)) (Nat.mul_le_mul_left c ?_)
      have hq := hf.convex (i-1)
      rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at hq
      rw [show i+1-1=i by omega]
      omega

/-- Every full consecutive block pays exactly the slowest crossing time
plus the fixed cost of sending the two fastest runners out and back.
All weights and these prices are scaled by c. -/
theorem window (hf : Good f) (hc : 2 ≤ c) (n : ℕ) :
    ∑ i ∈ Ioc n (n+c), auxiliary f c i = c*(f (n+c) + fee f) := by
  induction n with
  | zero =>
    rw [zero_add]
    calc
      _ = ∑ _i ∈ Ioc 0 c, (f c + fee f) := sum_congr rfl (fun _ hi =>
        aux_first (mem_Ioc.mp hi).2)
      _ = _ := by simp
  | succ n ih =>
    rw [show n+1+c=n+c+1 by omega]
    have eq := sum_Ioc_consecutive (auxiliary f c)
      (show n ≤ n+1 by omega) (show n+1 ≤ n+c+1 by omega)
    rw [sum_Ioc_succ_top (show n ≤ n+c by omega), ih, aux_next hc (by omega),
        show n+c+1-c = n+1 by omega, show n+c+1-1 = n+c by omega] at eq
    have e1 : Ioc n (n+1) = {n+1} := by ext i; simp
    rw [e1,sum_singleton] at eq
    have es := Nat.sub_add_cancel (hf.inc.monotone (show n+c ≤ n+c+1 by omega))
    nlinarith [congrArg (fun a => c*a) es]

/-! ## Dual weights covering fast and slow travellers -/

def cutoff (f : ℕ → ℕ) (c : ℕ) := c * fee f + c

def weight (f : ℕ → ℕ) (c i : ℕ) :=
  if cutoff f c ≤ i then auxiliary f c i else c*(fee f - f i)

def value (f : ℕ → ℕ) (c : ℕ) (A : Party) := ∑ i ∈ A, weight f c i

theorem early_prefix (hf : Good f) (M : ℕ) :
    ∑ i ∈ people M, (fee f - f i) ≤ f M + fee f := by
  induction M with
  | zero => simp [people]
  | succ M ih =>
    unfold people at *
    rw [sum_Ioc_succ_top (Nat.zero_le M)]
    by_cases h : M < 2
    · interval_cases M <;>
        norm_num [fee,sum_Ioc_succ_top] <;> omega
    have hstep : fee f - f (M+1) ≤ f (M+1) - f M := by
      have hsmall := hf.fast
      have hnext := hf.inc.monotone (show 3 ≤ M+1 by omega)
      have hdiff : f 3 - f 2 ≤ f (M+1) - f M := by
        have hmono : Monotone (fun i => f (i+1) - f i) := by
          apply monotone_nat_of_le_succ
          intro i
          have := hf.convex i
          change f (i+1) - f i ≤ f (i+2) - f (i+1)
          omega
        exact hmono (show 2 ≤ M by omega)
      unfold fee
      omega
    have hi := hf.inc.monotone (show M ≤ M+1 by omega)
    omega

theorem early (hf : Good f) (h : A ⊆ people M) (hs : M < cutoff f c) :
    value f c A ≤ c * (f M + fee f) := by
  apply le_trans _ (Nat.mul_le_mul_left c (early_prefix hf M))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset h)
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Ioc.mp (h hi)).2
  rw [weight,if_neg (by omega)]

/-- When the slowest member of a trip is late enough, even the prices of
all fast runners are bounded by the smallest auxiliary weight in the top
window. Compare prices above this baseline with the entire window. -/
theorem late (hf : Good f) (hc : 2 ≤ c) (hn : c*fee f ≤ n)
    (h : A ⊆ people (n+c)) (ht : A.card ≤ c) :
    value f c A ≤ c * (f (n+c) + fee f) := by
  let base := auxiliary f c n
  let inc (i : ℕ) := auxiliary f c i - base
  have upper (i : ℕ) : weight f c i ≤ base + inc i := by
    unfold weight
    split
    · unfold inc
      omega
    · have hs := Nat.mul_le_mul_left c (show fee f - f i ≤ fee f by omega)
      have hb : n ≤ base := aux_big hf hc n
      omega
  have pzero : ∑ i ∈ Ioc 0 n, inc i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact Nat.sub_eq_zero_of_le (aux_mono hf hc (mem_Ioc.mp hi).2)
  have eq : ∑ i ∈ people (n+c), inc i = ∑ i ∈ Ioc n (n+c), inc i := by
    unfold people
    rw [← sum_Ioc_consecutive inc (Nat.zero_le n) (Nat.le_add_right n c),pzero,zero_add]
  calc
    _ ≤ ∑ i ∈ A, (base + inc i) := sum_le_sum (fun i _ => upper i)
    _ = A.card*base + ∑ i ∈ A, inc i := by simp [sum_add_distrib]
    _ ≤ c*base + ∑ i ∈ people (n+c), inc i :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ht) (sum_le_sum_of_subset h)
    _ = ∑ i ∈ Ioc n (n+c), (base + inc i) := by rw [eq]; simp [sum_add_distrib]
    _ = ∑ i ∈ Ioc n (n+c), auxiliary f c i := by
      apply sum_congr rfl
      intro i hi
      exact Nat.add_sub_of_le (aux_mono hf hc (mem_Ioc.mp hi).1.le)
    _ = _ := window hf hc _

theorem outward (hf : Good f) (hc : 2 ≤ c) (h : A ⊆ people n) (ht : legal c A) :
    value f c A ≤ c * (f (top A) + fee f) := by
  have hp : A ⊆ people (top A) :=
    fun _ hi => mem_Ioc.mpr ⟨(mem_Ioc.mp (h hi)).1,member_le hi⟩
  by_cases hs : top A < cutoff f c
  · exact early hf hp hs
  unfold cutoff at hs
  have he : top A - c + c = top A := by omega
  have hb := late hf hc (show c*fee f ≤ top A-c by omega) (he.symm ▸ hp : A ⊆ people (top A-c+c)) ht.2
  rwa [he] at hb

theorem back (hf : Good f) (hc : 2 ≤ c) (ht : legal c A) :
    c * fee f ≤ c * f (top A) + value f c A := by
  obtain ⟨i,hi⟩ := ht.1
  have hv : weight f c i ≤ value f c A :=
    single_le_sum (f := weight f c) (fun _ _ => Nat.zero_le _) hi
  have hm := hf.inc.monotone (member_le hi)
  have hk : c * fee f ≤ c * f i + weight f c i := by
    unfold weight
    split
    · rename_i h
      unfold cutoff at h
      have := aux_big hf hc i
      omega
    · rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
  exact hk.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hm) hv)

theorem total_bound (hf : Good f) (hc : 2 ≤ c) (h : Schedule f c (people n) S t) :
    value f c S ≤ c * (t + fee f) := by
  induction h with
  | last hs h => exact outward hf hc hs h
  | @step S A B t hs ha fa hb fb _ ih =>
    have h1 := outward hf hc (ha.trans hs) fa
    have h2 := back hf hc fb
    have h3 := sum_sdiff (f := weight f c) ha
    have d : Disjoint (S \ A) B :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx)
    unfold value at *
    rw [sum_union d] at ih
    nlinarith

/-! ## A matching four-trip upper bound -/

theorem single_legal (hc : 2 ≤ c) (i : ℕ) : legal c {i} := by
  simp [legal]
  omega

theorem T_upper (hf : Good f) (hc : 2 ≤ c) (hn : 2 ≤ n) :
    T f c (n+c) ≤ T f c n + f (n+c) + fee f := by
  let U := people (n+c)
  let H : Party := {1,2}
  let A := Ioc n (n+c)
  let S₁ := U \ {2}
  have e1 : (U \ H) ∪ {1} = S₁ := by
    ext i
    simp only [S₁,U,H,people,mem_union,mem_sdiff,mem_Ioc,mem_insert,mem_singleton]
    omega
  have e2 : (S₁ \ A) ∪ {2} = people n := by
    ext i
    simp only [S₁,U,A,people,mem_union,mem_sdiff,mem_Ioc,mem_singleton]
    omega
  have sch : Schedule f c U U
      (f (top H) + f (top {1}) + (f (top A) + f (top {2}) + T f c n)) := by
    refine .step (A:=H) (B:={1}) (by rfl) ?_ ?_ ?_ (single_legal hc _) ?_
    · intro i hi
      simp only [U,H,people,mem_Ioc,mem_insert,mem_singleton] at hi ⊢
      omega
    · norm_num [H,legal]
      omega
    · intro i hi
      simp only [U,H,people,mem_sdiff,mem_Ioc,mem_insert,mem_singleton] at hi ⊢
      omega
    rw [e1]
    refine .step (A:=A) (B:={2}) sdiff_subset ?_ ?_ ?_ (single_legal hc _) ?_
    · intro i hi
      simp only [S₁,U,A,people,mem_sdiff,mem_Ioc,mem_singleton] at hi ⊢
      omega
    · unfold legal A
      rw [← card_pos, Nat.card_Ioc]
      omega
    · intro i hi
      simp only [S₁,U,A,people,mem_sdiff,mem_Ioc,mem_singleton] at hi ⊢
      omega
    rw [e2]
    exact lift_schedule (optimal hc (by omega)) (people_mono (by omega))
  have hH : f (top H) ≤ f 2 := by
    apply hf.inc.monotone
    apply top_le
    intro i hi
    simp only [H,mem_insert,mem_singleton] at hi
    omega
  have hA : f (top A) ≤ f (n+c) :=
    hf.inc.monotone (top_le (fun _ hi => (mem_Ioc.mp hi).2))
  have ht (i : ℕ) : top {i} = i := by simp [top]
  apply (T_le sch).trans
  rw [ht,ht]
  unfold fee
  omega

/-! ## Eventual stabilization -/

theorem value_block (hf : Good f) (hc : 2 ≤ c) (hn : cutoff f c ≤ n) :
    value f c (people (n+c)) = value f c (people n) + c*(f (n+c) + fee f) := by
  unfold value people
  rw [← sum_Ioc_consecutive (weight f c) (Nat.zero_le n) (Nat.le_add_right n c)]
  rw [← window hf hc n]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [weight,if_pos (hn.trans (mem_Ioc.mp hi).1.le)]

noncomputable def slack (f : ℕ → ℕ) (c n : ℕ) :=
  c*(T f c n + fee f) - value f c (people n)

theorem slack_eq (hf : Good f) (hc : 2 ≤ c) (hn : cutoff f c ≤ n) :
    slack f c n + value f c (people n) = c*(T f c n + fee f) :=
  Nat.sub_add_cancel (total_bound hf hc (optimal hc (by unfold cutoff at hn; omega)))

theorem slack_le (hf : Good f) (hc : 2 ≤ c) (hn : cutoff f c ≤ n) :
    slack f c (n+c) ≤ slack f c n := by
  have h1 := slack_eq hf hc hn
  have h2 := slack_eq hf hc (show cutoff f c ≤ n+c by omega)
  have h3 := value_block hf hc hn
  have h4 := Nat.mul_le_mul_left c (T_upper hf hc (show 2 ≤ n by unfold cutoff at hn; omega))
  nlinarith

theorem slack_constant (hf : Good f) (hc : 2 ≤ c) (hn : cutoff f c ≤ n)
    (he : slack f c (n+c) = slack f c n) :
    T f c (n+c) = T f c n + f (n+c) + fee f := by
  have h1 := slack_eq hf hc hn
  have h2 := slack_eq hf hc (show cutoff f c ≤ n+c by omega)
  have h3 := value_block hf hc hn
  apply Nat.eq_of_mul_eq_mul_left (show 0 < c by omega)
  nlinarith

/-- The window sum is nonincreasing, and is constant from a minimizing index
onwards. The difference of consecutive window sums is the required difference. -/
theorem sliding_sum (f : ℕ → ℕ) (d k : ℕ) (h : ∀ i ≥ k, f (i+d) ≤ f i) :
    ∃ N ≥ k, ∀ i ≥ N, f (i+d) = f i := by
  let F := fun n => ∑ i ∈ range d, f (n+i)
  have slide (n : ℕ) : F (n+1) + f n = F n + f (n+d) := by
    have e := (sum_range_succ' (fun i => f (n+i)) d).symm.trans
      (sum_range_succ (fun i => f (n+i)) d)
    simpa [F,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  let E : Set ℕ := {a | ∃ i ≥ k, F i = a}
  obtain ⟨N,hN,eN⟩ := (Nat.sInf_mem (show E.Nonempty from ⟨F k,k,le_rfl,rfl⟩) :
    ∃ i ≥ k, F i = sInf E)
  have hmin (i : ℕ) (hi : k ≤ i) : F N ≤ F i := by
    rw [eN]
    exact Nat.sInf_le (s := E) ⟨i,hi,rfl⟩
  have hle (i : ℕ) (hi : N ≤ i) : F i ≤ F N := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have h1 := slide i
      have h2 := h i (by omega)
      omega
  refine ⟨N,hN,fun i hi => ?_⟩
  have h1 := slide i
  have h2 := hmin (i+1) (by omega)
  have h3 := hle i hi
  have h4 := h i (by omega)
  omega

/-- For every fixed capacity of at least two, adding c more slow travellers
eventually always costs just their slowest crossing time and the fee. -/
theorem recurrence (f : ℕ → ℕ) (hf : Good f) (c : ℕ) (hc : 2 ≤ c) :
    ∃ N, ∀ n ≥ N, T f c (n+c) = T f c n + f (n+c) + fee f := by
  obtain ⟨N,hN,h⟩ := sliding_sum (slack f c) c (cutoff f c) (fun _ => slack_le hf hc)
  exact ⟨N,fun n hn => slack_constant hf hc (hN.trans hn) (h n hn)⟩


end ConvexTorch

namespace ConvexTorch
open Finset

/-- Cost of an outward trip by the k fastest people, plus all their
individual returns. This permits k−1 additional outward trips. -/
def charge (f : ℕ → ℕ) (k : ℕ) := f k + ∑ i ∈ people k, f i

/-- Minimize the charge per additional trip over all admissible group sizes. -/
def Cheapest (f : ℕ → ℕ) (c k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ c ∧ ∀ r, 2 ≤ r → r ≤ c →
    (r-1)*charge f k ≤ (k-1)*charge f r

theorem exists_cheapest (f : ℕ → ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ∃ k, Cheapest f c k := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image (Icc 2 c)
    (fun i => (charge f i : ℚ) / ((i-1 : ℕ) : ℚ))
    ⟨2,mem_Icc.mpr ⟨le_rfl,hc⟩⟩
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  refine ⟨k,hk₁,hk₂,?_⟩
  intro r hr hrc
  have hk' : 0 < ((k-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k-1 by omega)
  have hr' : 0 < ((r-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-1 by omega)
  have h := (div_le_div_iff₀ hk' hr').mp (hmin r (mem_Icc.mpr ⟨hr,hrc⟩))
  rw [Nat.mul_comm (r-1), Nat.mul_comm (k-1)]
  exact_mod_cast h

private theorem prefix_minimum {f : ℕ → ℕ} {n : ℕ} {A : Party}
    (hf : StrictMono f) (h : A ⊆ people n) :
    (∑ i ∈ people A.card, f i) ≤ ∑ i ∈ A, f i := by
  have he : (people A.card).card = A.card := by simp [people]
  apply sum_sdiff_le_sum_sdiff.mp
  apply le_trans (sum_le_card_nsmul (people A.card \ A) f (f A.card) (fun i hi =>
    hf.monotone (mem_Ioc.mp (mem_sdiff.mp hi).1).2))
  rw [card_sdiff_comm he]
  apply card_nsmul_le_sum
  intro i hi
  obtain ⟨hiA,hin⟩ := mem_sdiff.mp hi
  have hpos := (mem_Ioc.mp (h hiA)).1
  exact hf.monotone (le_of_not_gt fun hie => hin (mem_Ioc.mpr ⟨hpos,hie.le⟩))

private theorem charge_bound {f : ℕ → ℕ} {c k r : ℕ}
    (hk : Cheapest f c k) (hr : r ≤ c) :
    r*charge f k ≤ charge f k + (k-1)*charge f r := by
  by_cases hr' : 2 ≤ r
  · have he : r*charge f k = charge f k + (r-1)*charge f k := by
      rw [← one_add_mul, Nat.add_comm 1, Nat.sub_add_cancel (by omega)]
    rw [he]
    exact Nat.add_le_add_left (hk.2.2 r hr' hr) _
  · interval_cases r <;> simp

/-- Nonnegative fast-runner weights fund every admissible outward party.
Only runners with strictly positive contribution are needed in the comparison. -/
theorem fee_early {f : ℕ → ℕ} {c k n : ℕ} {A : Party} (hf : StrictMono f)
    (hk : Cheapest f c k) (h : A ⊆ people n) (ht : A.card ≤ c) :
    (∑ i ∈ A, (charge f k - (k-1)*f i)) ≤ (k-1)*f (top A) + charge f k := by
  let B := A.filter fun i => (k-1)*f i < charge f k
  have hBA : B ⊆ A := filter_subset _ _
  have hB : B ⊆ people (top A) := fun _ hi =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (h (hBA hi))).1, member_le (hBA hi)⟩
  have hb : B.card ≤ top A := by simpa [people] using card_le_card hB
  have hcost : charge f B.card ≤ f (top A) + ∑ i ∈ B, f i :=
    Nat.add_le_add (hf.monotone hb) (prefix_minimum hf hB)
  have hmin := charge_bound hk ((card_le_card hBA).trans ht)
  have hmul := Nat.mul_le_mul_left (k-1) hcost
  rw [Nat.mul_add] at hmul
  have hsum : (∑ i ∈ B, (charge f k - (k-1)*f i)) +
      (k-1)*(∑ i ∈ B, f i) = B.card*charge f k := by
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ B, charge f k := sum_congr rfl fun _ hi =>
        Nat.sub_add_cancel (mem_filter.mp hi).2.le
      _ = _ := by simp
  rw [← sum_subset hBA]
  · omega
  · intro i hi hin
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hlt => hin (mem_filter.mpr ⟨hi,hlt⟩))

end ConvexTorch

namespace ConvexTorch
open Finset

/-- With the first j runners already on the right bank and j slow groups
left on the left bank, cross each slow group and bring one runner back.
The runners return in decreasing order. -/
theorem block_tail {f : ℕ → ℕ} {c n j m : ℕ} (hf : StrictMono f) (hc : 2 ≤ c)
    (hn : 2 ≤ n) (hj : j ≤ n) (hm : n+c*j ≤ m) :
    ∃ t, Schedule f c (people m) (people (n+c*j) \ people j) t ∧
      t ≤ T f c n + (∑ i ∈ people j, f i) +
        ∑ i ∈ range j, f (n+c*(i+1)) := by
  induction j with
  | zero =>
    have h0 : people 0 = ∅ := by simp [people]
    refine ⟨T f c n, ?_, ?_⟩
    · rw [mul_zero,add_zero,h0,sdiff_empty]
      exact lift_schedule (optimal hc (by omega)) (people_mono (by omega))
    · simp [h0]
  | succ j ih =>
    have hs : n+c*(j+1) = n+c*j+c := by ring
    obtain ⟨t,ht,hcost⟩ := ih (by omega) (by omega)
    let A := Ioc (n+c*j) (n+c*(j+1))
    let S := people (n+c*(j+1)) \ people (j+1)
    have he : (S \ A) ∪ {j+1} = people (n+c*j) \ people j := by
      ext i
      simp only [A,S,people,mem_union,mem_Ioc,mem_sdiff,mem_singleton]
      omega
    refine ⟨_, .step (S:=S) (A:=A) (B:={j+1}) (t:=t)
      (sdiff_subset.trans (people_mono hm)) ?_ ?_ ?_ ?_ ?_,?_⟩
    · intro i hi
      simp only [A,S,people,mem_sdiff,mem_Ioc] at hi ⊢
      omega
    · unfold legal A
      rw [← card_pos,Nat.card_Ioc]
      omega
    · intro i hi
      simp only [A,S,people,mem_sdiff,mem_Ioc,mem_singleton] at hi ⊢
      omega
    · simp [legal]
      omega
    · rwa [he]
    · have ha : f (top A) ≤ f (n+c*(j+1)) :=
        hf.monotone (top_le (fun _ h => (mem_Ioc.mp h).2))
      have hb : top {j+1} = j+1 := by simp [top]
      unfold people at *
      rw [hb, sum_Ioc_succ_top (Nat.zero_le j), sum_range_succ]
      omega

/-- Send the first k runners together. Return the kth, send each of the
k−1 slow groups of c, and bring back each remaining runner in turn. -/
theorem block_general {f : ℕ → ℕ} {c k n : ℕ} (hf : StrictMono f) (hk : 2 ≤ k)
    (hkc : k ≤ c) (hn : k ≤ n) :
    T f c (n+c*(k-1)) ≤ T f c n + f k + (∑ i ∈ people k, f i) +
      ∑ j ∈ Finset.range (k-1), f (n+c*(j+1)) := by
  obtain ⟨t,ht,hcost⟩ := block_tail hf (hk.trans hkc) (hk.trans hn)
    (show k-1 ≤ n by omega) (le_refl _)
  let m := n+c*(k-1)
  have hm : k ≤ m := hn.trans (Nat.le_add_right _ _)
  have he : (people m \ people k) ∪ {k} = people m \ people (k-1) := by
    ext i
    simp only [people,mem_union,mem_Ioc,mem_sdiff,mem_singleton]
    omega
  have sch : Schedule f c (people m) (people m)
      (f (top (people k)) + f (top {k}) + t) := by
    refine .step (A:=people k) (B:={k}) (by rfl) (people_mono hm) ?_ ?_ ?_ ?_
    · unfold legal people
      rw [← card_pos,Nat.card_Ioc]
      omega
    · intro i hi
      simp only [people,mem_sdiff,mem_Ioc,mem_singleton] at hi ⊢
      omega
    · simp [legal]
      omega
    · rwa [he]
  apply (T_le sch).trans
  have ha : f (top (people k)) ≤ f k := hf.monotone (top_le (fun _ h => (mem_Ioc.mp h).2))
  have hb : top {k} = k := by simp [top]
  have e : ∑ i ∈ people k, f i = (∑ i ∈ people (k-1), f i) + f k := by
    have hh := sum_Ioc_succ_top (Nat.zero_le (k-1)) f
    rwa [show k-1+1 = k by omega] at hh
  rw [hb,e]
  omega


end ConvexTorch

namespace ConvexTorch
open Finset

/-! ## A lower bound from counts above each threshold

At level i a trip of capacity c can change the number of people still
to cross with label at least i by at most c. Its ceiling after division
by c therefore changes by at most one. -/

def demand (S : Party) (c i : ℕ) :=
  ((S.filter (fun j => i ≤ j)).card + (c-1)) / c

def rise (g : ℕ → ℕ) (i : ℕ) := g i - g (i-1)

def layers (g : ℕ → ℕ) (c n : ℕ) (S : Party) :=
  ∑ i ∈ people n, rise g i * demand S c i

variable {c n i : ℕ} {A S U : Party} {g : ℕ → ℕ}

theorem demand_mono (h : S ⊆ U) : demand S c i ≤ demand U c i := by
  exact Nat.div_le_div_right (Nat.add_le_add_right (card_le_card (filter_subset_filter _ h)) _)

theorem layers_mono (h : S ⊆ U) : layers g c n S ≤ layers g c n U := by
  exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (demand_mono h)

theorem demand_le (hc : 2 ≤ c) (ht : A.card ≤ c) :
    demand S c i ≤ demand (S \ A) c i + (if i ≤ top A then 1 else 0) := by
  let P := fun j => i ≤ j
  have sub : S.filter P ⊆ (S \ A).filter P ∪ A.filter P := by
    intro j hj
    simp only [mem_filter, mem_union, mem_sdiff] at *
    tauto
  split
  · have h' := (card_le_card sub).trans (card_union_le _ _)
    have hA := (card_filter_le A P).trans ht
    unfold demand
    change ((S.filter P).card + (c-1))/c ≤ (((S \ A).filter P).card + (c-1))/c + 1
    rw [← Nat.add_div_right _ (by omega : 0 < c)]
    exact Nat.div_le_div_right (by omega)
  · rename_i hn
    have sub' : S.filter P ⊆ (S \ A).filter P := by
      intro j hj
      rcases mem_union.mp (sub hj) with hm|hm
      · exact hm
      obtain ⟨ha, hp⟩ := mem_filter.mp hm
      exact False.elim (hn (le_trans hp (member_le ha)))
    exact Nat.div_le_div_right (Nat.add_le_add_right (card_le_card sub') _)

theorem rise_sum (hg : Monotone g) (h0 : g 0 = 0) (n : ℕ) :
    ∑ i ∈ people n, rise g i = g n := by
  induction n with
  | zero => simp [people,h0]
  | succ n ih =>
    unfold people at *
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih]
    simp [rise, Nat.add_sub_of_le (hg (show n ≤ n+1 by omega))]

theorem layers_drop (hc : 2 ≤ c) (ht : A.card ≤ c) (hg : Monotone g)
    (h0 : g 0 = 0) :
    layers g c n S ≤ layers g c n (S \ A) + g (top A) := by
  let H : ℕ → ℕ := fun i => if i ≤ top A then 1 else 0
  have hsum : (∑ i ∈ people n, rise g i * H i) ≤ g (top A) := by
    simp only [H,mul_ite,mul_one,mul_zero,← sum_filter]
    rw [← rise_sum hg h0 (top A)]
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,hj⟩
  refine le_trans ?_ (Nat.add_le_add_left hsum _)
  unfold layers
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (demand_le hc ht)

theorem demand_full (c i n : ℕ) : demand (people n) c i =
    ((n - (i-1)) + (c-1))/c := by
  have e : (people n).filter (fun j => i ≤ j) = Ioc (i-1) n := by
    ext j
    simp only [people,mem_filter,mem_Ioc]
    omega
  rw [demand,e,Nat.card_Ioc]

theorem layers_block (hc : 2 ≤ c) (hg : Monotone g) (h0 : g 0 = 0) (n : ℕ) :
    layers g c (n+c) (people (n+c)) = layers g c n (people n) + g (n+c) := by
  have hprefix (i : ℕ) (hi : i ∈ people n) :
      demand (people (n+c)) c i = demand (people n) c i + 1 := by
    have := mem_Ioc.mp hi
    rw [demand_full,demand_full,← Nat.add_div_right _ (by omega : 0 < c)]
    congr 1
    omega
  have htail (i : ℕ) (hi : i ∈ Ioc n (n+c)) :
      demand (people (n+c)) c i = 1 := by
    have := mem_Ioc.mp hi
    rw [demand_full]
    apply Nat.div_eq_of_lt_le <;> omega
  rw [← rise_sum hg h0 (n+c)]
  unfold layers people at *
  rw [← sum_Ioc_consecutive _ (Nat.zero_le n) (Nat.le_add_right n c),
      ← sum_Ioc_consecutive (rise g) (Nat.zero_le n) (Nat.le_add_right n c),
      ← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [hprefix i hi,mul_add,mul_one]
  · apply sum_congr rfl
    intro i hi
    rw [htail i hi,mul_one]

end ConvexTorch

namespace ConvexTorch
open Finset

/-! ## A potential for arbitrary strictly increasing integer times

Write W = charge f k, D = k-1 for an optimal runner group k.
We count D units per unit time. A slow person has individual price W.
The layer potential adds the part of the cost above (c-1)W. -/

def hurdle (f : ℕ → ℕ) (c k : ℕ) := (c-1)*charge f k

def surcharge (f : ℕ → ℕ) (c k i : ℕ) := (k-1)*f i - hurdle f c k

def ticket (f : ℕ → ℕ) (c k i : ℕ) :=
  if hurdle f c k ≤ (k-1)*f i then charge f k else charge f k - (k-1)*f i

def potential (f : ℕ → ℕ) (c k n : ℕ) (S : Party) :=
  (∑ i ∈ S, ticket f c k i) + layers (surcharge f c k) c n S

variable {f : ℕ → ℕ} {c k n t : ℕ} {A S U : Party}

theorem surcharge_mono (hf : StrictMono f) : Monotone (surcharge f c k) :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (hf.monotone h)) _

theorem surcharge_zero (hf : StrictMono f) (hk : Cheapest f c k) :
    surcharge f c k 0 = 0 := by
  apply Nat.sub_eq_zero_of_le
  exact Nat.mul_le_mul (Nat.sub_le_sub_right hk.2.1 1)
    ((hf.monotone (Nat.zero_le k)).trans (Nat.le_add_right _ _))

theorem hurdle_add (f : ℕ → ℕ) (k : ℕ) (hc : 2 ≤ c) :
    hurdle f c k + charge f k = c*charge f k := by
  unfold hurdle
  rw [← Nat.succ_mul, show (c-1).succ=c by omega]

theorem trip_cost (hf : StrictMono f) (hk : Cheapest f c k)
    (h : A ⊆ people n) (ht : A.card ≤ c) :
    (∑ i ∈ A, ticket f c k i) + surcharge f c k (top A) ≤
      (k-1)*f (top A) + charge f k := by
  have hc : 2 ≤ c := hk.1.trans hk.2.1
  unfold surcharge
  by_cases hm : hurdle f c k ≤ (k-1)*f (top A)
  · have hsum : (∑ i ∈ A, ticket f c k i) ≤ c * charge f k := by
      refine le_trans ?_ (Nat.mul_le_mul_right (charge f k) ht)
      rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i _
      unfold ticket
      split <;> omega
    have := hurdle_add f k hc
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), add_zero]
    refine le_trans (le_of_eq ?_) (fee_early hf hk h ht)
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.mul_le_mul_left (k-1) (hf.monotone (member_le hi))
    rw [ticket,if_neg (by omega)]

theorem forward_drop (hf : StrictMono f) (hk : Cheapest f c k)
    (hs : S ⊆ people n) (ha : A ⊆ S) (ht : legal c A) :
    potential f c k n S ≤
      potential f c k n (S \ A) + (k-1)*f (top A) + charge f k := by
  have h₁ := trip_cost hf hk (ha.trans hs) ht.2
  have h₂ := layers_drop (n:=n) (S:=S) (hk.1.trans hk.2.1) ht.2
    (surcharge_mono hf) (surcharge_zero hf hk)
  have h₃ := sum_sdiff (f:=ticket f c k) ha
  unfold potential
  omega

theorem return_cost (hf : StrictMono f) (h : Disjoint S A)
    (ht : legal c A) :
    potential f c k n S + charge f k ≤
      potential f c k n (S ∪ A) + (k-1)*f (top A) := by
  obtain ⟨i,hi⟩ := ht.1
  have h₁ : ticket f c k i ≤ ∑ j ∈ A, ticket f c k j :=
    single_le_sum (f:=ticket f c k) (fun _ _ => Nat.zero_le _) hi
  have h₂ := Nat.mul_le_mul_left (k-1) (hf.monotone (member_le hi))
  have h₃ : charge f k ≤ ticket f c k i + (k-1)*f i := by
    unfold ticket
    split <;> omega
  have h₄ := layers_mono (g:=surcharge f c k) (c:=c) (n:=n)
    (show S ⊆ S ∪ A from subset_union_left)
  unfold potential
  rw [sum_union h]
  omega

theorem any_schedule (hf : StrictMono f) (hk : Cheapest f c k)
    (h : Schedule f c (people n) S t) :
    potential f c k n S ≤ (k-1)*t + charge f k := by
  induction h with
  | last hs ht =>
    have h₁ := forward_drop hf hk hs (by rfl) ht
    have hc : 2 ≤ c := hk.1.trans hk.2.1
    simpa [potential, layers, demand, Nat.div_eq_of_lt (show c-1 < c by omega)] using h₁
  | @step S A B t hs ha fa hb fb _ ih =>
    have d : Disjoint (S \ A) B :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx)
    have h₁ := forward_drop hf hk hs ha fa
    have h₂ := return_cost (n:=n) (k:=k) hf d fb
    rw [Nat.mul_add,Nat.mul_add]
    omega

theorem hurdle_le (hf : StrictMono f) (hk : Cheapest f c k)
    (hn : hurdle f c k ≤ n) :
    hurdle f c k ≤ (k-1)*f n := by
  have := hk.1
  exact hn.trans ((hf.id_le n).trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem potential_block (hf : StrictMono f) (hk : Cheapest f c k)
    (hn : hurdle f c k ≤ n) :
    potential f c k (n+c) (people (n+c)) =
      potential f c k n (people n) + (k-1)*f (n+c) + charge f k := by
  have hc := hk.1.trans hk.2.1
  have hsum : (∑ i ∈ Ioc n (n+c), ticket f c k i) = c * charge f k := by
    calc
      _ = ∑ _i ∈ Ioc n (n+c), charge f k := by
        apply sum_congr rfl
        intro i hi
        rw [ticket,if_pos (hurdle_le hf hk (hn.trans (mem_Ioc.mp hi).1.le))]
      _ = _ := by simp
  unfold potential
  rw [layers_block hc (surcharge_mono hf) (surcharge_zero hf hk)]
  unfold people
  rw [← sum_Ioc_consecutive _ (Nat.zero_le n) (Nat.le_add_right n c),hsum,surcharge]
  have h₁ := hurdle_le hf hk (hn.trans (Nat.le_add_right n c))
  have h₂ := hurdle_add f k hc
  omega

def addition (f : ℕ → ℕ) (c k n : ℕ) :=
  charge f k + ∑ j ∈ range (k-1), f (n+c*(j+1))

theorem potential_many (hf : StrictMono f) (hk : Cheapest f c k)
    (hn : hurdle f c k ≤ n) (r : ℕ) :
    potential f c k (n+c*r) (people (n+c*r)) =
      potential f c k n (people n) + (k-1)*(∑ j ∈ range r, f (n+c*(j+1))) +
      r*charge f k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,Nat.mul_succ c r, ← add_assoc,
      potential_block hf hk (hn.trans (Nat.le_add_right n (c*r))),ih]
    ring

theorem increment (hf : StrictMono f) (hk : Cheapest f c k)
    (hn : hurdle f c k ≤ n) :
    potential f c k (n+c*(k-1)) (people (n+c*(k-1))) =
      potential f c k n (people n) + (k-1)*addition f c k n := by
  rw [potential_many hf hk hn]
  unfold addition
  ring

end ConvexTorch

namespace ConvexTorch
open Finset

variable {f : ℕ → ℕ} {c k n : ℕ}

/-- An integer gap between the optimum and the lower bound. -/
noncomputable def gap (f : ℕ → ℕ) (c k n : ℕ) :=
  (k-1)*T f c n + charge f k - potential f c k n (people n)

theorem gap_eq (hf : StrictMono f) (hk : Cheapest f c k) (hn : k ≤ n) :
    gap f c k n + potential f c k n (people n) = (k-1)*T f c n + charge f k := by
  have hk' := hk.1
  exact Nat.sub_add_cancel (any_schedule hf hk (optimal (hk.1.trans hk.2.1) (by omega)))

theorem gap_le (hf : StrictMono f) (hk : Cheapest f c k)
    (hn : k + hurdle f c k ≤ n) :
    gap f c k (n+c*(k-1)) ≤ gap f c k n := by
  have e₁ := gap_eq hf hk (show k ≤ n by omega)
  have e₂ := gap_eq hf hk (show k ≤ n+c*(k-1) by omega)
  rw [increment hf hk (by omega)] at e₂
  have ht : T f c (n+c*(k-1)) ≤ T f c n + addition f c k n := by
    simpa only [addition,charge,add_assoc] using block_general hf hk.1 hk.2.1 (show k ≤ n by omega)
  have hm := Nat.mul_le_mul_left (k-1) ht
  rw [Nat.mul_add] at hm
  omega

/-- Every minimizer of charge per extra trip gives an eventual exact
recurrence, for arbitrary strictly increasing natural crossing times. -/
theorem arbitrary_times (hf : StrictMono f) (hk : Cheapest f c k) :
    ∃ N, ∀ n ≥ N, T f c (n+c*(k-1)) = T f c n + charge f k +
      ∑ j ∈ range (k-1), f (n+c*(j+1)) := by
  obtain ⟨N,hN,he⟩ := sliding_sum (gap f c k) (c*(k-1)) (k + hurdle f c k)
    (fun _ => gap_le hf hk)
  refine ⟨N,fun n hn => ?_⟩
  have h₁ := gap_eq hf hk (show k ≤ n by omega)
  have h₂ := gap_eq hf hk (show k ≤ n+c*(k-1) by omega)
  rw [he n hn, increment hf hk (by omega)] at h₂
  have hk' := hk.1
  rw [add_assoc]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k-1 by omega)
  rw [Nat.mul_add]
  unfold addition at h₂
  omega

theorem exists_recurrence (hf : StrictMono f) (hc : 2 ≤ c) :
    ∃ k, Cheapest f c k ∧ ∃ N, ∀ n ≥ N,
      T f c (n+c*(k-1)) = T f c n + charge f k +
        ∑ j ∈ range (k-1), f (n+c*(j+1)) := by
  obtain ⟨k,hk⟩ := exists_cheapest f hc
  exact ⟨k,hk,arbitrary_times hf hk⟩

end ConvexTorch

/-! ## Explicit families of crossing times -/

namespace ConvexTorch
open Finset

theorem charge_two (f : ℕ → ℕ) : charge f 2 = fee f := by
  norm_num [charge, people, sum_Ioc_succ_top, fee]
  omega

/-- The convexity and initial growth assumptions make a pair optimal. -/
theorem Good.cheapest {f : ℕ → ℕ} {c : ℕ} (hf : Good f) (hc : 2 ≤ c) :
    Cheapest f c 2 := by
  refine ⟨le_rfl,hc,?_⟩
  intro r hr _
  have hfirst := early_prefix hf r
  have hsum : r*fee f ≤ (∑ i ∈ people r, (fee f - f i)) + ∑ i ∈ people r, f i := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ people r, fee f := by simp [people]
      _ ≤ _ := sum_le_sum fun i _ => by omega
  rw [charge_two, Nat.sub_mul, one_mul, show 2-1=1 by rfl, one_mul]
  unfold charge
  omega

/-- Strictly increasing polynomial crossing times of any integral degree ≥ 2. -/
theorem good_power {d : ℕ} (hd : 2 ≤ d) : Good (fun i : ℕ => i^d) := by
  refine ⟨fun _ _ h => Nat.pow_lt_pow_left h (by omega),?_,?_⟩
  · intro i
    suffices ∀ j : ℕ, (i+1)^j + (i+1)^j ≤ i^j + (i+2)^j from this d
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ]
      have h := Nat.mul_le_mul_right (i+1) ih
      nlinarith [Nat.pow_le_pow_left (show i ≤ i+2 by omega) j]
  · rw [one_pow]
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ d _ ih =>
      rw [pow_succ, pow_succ]
      omega

/-- Exponential crossing times of any integral base ≥ 2. -/
theorem good_exponential {b : ℕ} (hb : 2 ≤ b) : Good (fun i : ℕ => b^i) := by
  refine ⟨fun _ _ h => Nat.pow_lt_pow_right (by omega) h,?_,?_⟩
  · intro i
    have h := Nat.mul_le_mul_left (b^(i+1)) hb
    rw [pow_succ b (i+1)]
    omega
  · nlinarith [Nat.mul_le_mul_left (b^2) hb]

theorem cheapest_power {d c : ℕ} (hd : 2 ≤ d) (hc : 2 ≤ c) :
    Cheapest (fun i : ℕ => i^d) c 2 :=
  (good_power hd).cheapest hc

theorem cheapest_exponential {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Cheapest (fun i : ℕ => b^i) c 2 :=
  (good_exponential hb).cheapest hc

/-- For unit-spaced times the charge ratio is minimized by three runners
whenever the bridge can carry them. -/
theorem cheapest_id {c : ℕ} (hc : 3 ≤ c) : Cheapest id c 3 := by
  have hcharge (r : ℕ) : 2*charge id r = r^2 + 3*r := by
    unfold charge people
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le r)]
      simp only [id_eq] at *
      nlinarith
  refine ⟨by decide,hc,?_⟩
  intro r hr _
  have h3 : charge id 3 = 9 := by
    have := hcharge 3
    norm_num at this
    omega
  rw [h3,show 3-1=2 by rfl,hcharge]
  have hs : 6*r ≤ r^2 + 9 := by
    rcases le_total r 3 with h|h
    · interval_cases r <;> decide
    · nlinarith
  omega

theorem cheapest_two (f : ℕ → ℕ) : Cheapest f 2 2 := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro r hr hr'
  rw [le_antisymm hr' hr]

/-- For powers, adding c people eventually costs their slowest crossing
time plus a fixed charge of 1 + 2·2^d. -/
theorem recurrence_power {d c : ℕ} (hd : 2 ≤ d) (hc : 2 ≤ c) :
    ∃ N, ∀ n ≥ N,
      T (fun i => i^d) c (n+c) = T (fun i => i^d) c n + (n+c)^d + (1+2*2^d) := by
  simpa [fee] using recurrence _ (good_power hd) c hc

/-- For squares the fixed charge is 9 for any capacity at least two. -/
theorem recurrence_squares {c : ℕ} (hc : 2 ≤ c) :
    ∃ N, ∀ n ≥ N,
      T (fun i => i^2) c (n+c) = T (fun i => i^2) c n + (n+c)^2 + 9 := by
  exact recurrence_power (d := 2) le_rfl hc

/-- For exponentials the fixed charge is b + 2·b². -/
theorem recurrence_exponential {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ N, ∀ n ≥ N,
      T (fun i => b^i) c (n+c) = T (fun i => b^i) c n + b^(n+c) + (b+2*b^2) := by
  simpa [fee] using recurrence _ (good_exponential hb) c hc

/-- For powers of two the fixed charge is 10. -/
theorem recurrence_twos {c : ℕ} (hc : 2 ≤ c) :
    ∃ N, ∀ n ≥ N,
      T (fun i => 2^i) c (n+c) = T (fun i => 2^i) c n + 2^(n+c) + 10 := by
  exact recurrence_exponential (b := 2) le_rfl hc

end ConvexTorch

namespace ConvexTorch

open Finset

/-- The first c weights are written in nondecreasing order. The map τ
assigns the corresponding ranks to the travellers and fixes later labels. -/
structure SortedBase (f : ℕ → ℕ) (c : ℕ) (u τ : ℕ → ℕ) : Prop where
  inc : MonotoneOn u (Set.Icc 1 c)
  gap : u c ≤ u 1 + (f (c+1) - f c)
  inj : Function.Injective τ
  small : ∀ i, 1 ≤ i → i ≤ c → 1 ≤ τ i ∧ τ i ≤ c
  fixed : ∀ i, c < i → τ i = i
  «prefix» : ∀ m, 2 ≤ m → m ≤ c → ∑ i ∈ people m, u (τ i) = f m + fee f
  first : u (τ 1) = 2*f 2
  ret : ∀ i, 1 ≤ i → i ≤ c → fee f ≤ u (τ i) + f i

/-- Extend the ranked weights by matching each new c-term window
to the crossing cost plus the fee. -/
def sharp (f : ℕ → ℕ) (c : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  if _ : 0 < c ∧ c < i then
    sharp f c u (i-c) + (f i - f (i-1))
  else u i
termination_by i
decreasing_by omega

variable {f u τ : ℕ → ℕ} {c n i j t : ℕ} {A S : Party}

theorem sharp_first (hi : i ≤ c) : sharp f c u i = u i := by
  rw [sharp, dif_neg (by omega)]

theorem sharp_next (hc : 2 ≤ c) (hi : c < i) :
    sharp f c u i = sharp f c u (i-c) + (f i - f (i-1)) := by
  rw [sharp, dif_pos (by omega)]

theorem sharp_rank (hu : SortedBase f c u τ) (hn : c ≤ n)
    (hi : i ∈ people n) : τ i ∈ people n := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  by_cases h : i ≤ c
  · exact mem_Ioc.mpr ⟨(hu.small _ hl h).1, (hu.small _ hl h).2.trans hn⟩
  rwa [hu.fixed _ (by omega)]

theorem sharp_perm (hu : SortedBase f c u τ) (hn : c ≤ n) :
    ∑ i ∈ people n, sharp f c u (τ i) = ∑ i ∈ people n, sharp f c u i := by
  have eq : (people n).image τ = people n := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact sharp_rank hu hn hj
    rw [card_image_of_injective _ hu.inj]
  have e := sum_image (s := people n) (g := τ) (f := sharp f c u) hu.inj.injOn
  rwa [eq, eq_comm] at e

theorem sharp_prefix (hu : SortedBase f c u τ) (h2 : 2 ≤ n) (hn : n ≤ c) :
    ∑ i ∈ people n, sharp f c u (τ i) = f n + fee f := by
  rw [← hu.prefix n h2 hn]
  exact sum_congr rfl fun _ hi => sharp_first
    (hu.small _ (mem_Ioc.mp hi).1 ((mem_Ioc.mp hi).2.trans hn)).2

theorem sharp_window (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ) (n : ℕ) :
    ∑ i ∈ Ioc n (n+c), sharp f c u i = f (n+c) + fee f := by
  induction n with
  | zero =>
    rw [zero_add]
    exact (sharp_perm hu le_rfl).symm.trans (sharp_prefix hu hc le_rfl)
  | succ n ih =>
    rw [show n+1+c=n+c+1 by omega]
    have eq := sum_Ioc_consecutive (sharp f c u)
      (show n ≤ n+1 by omega) (show n+1 ≤ n+c+1 by omega)
    rw [sum_Ioc_succ_top (show n ≤ n+c by omega), ih, sharp_next hc (by omega),
        show n+c+1-c = n+1 by omega, show n+c+1-1 = n+c by omega] at eq
    have e1 : Ioc n (n+1) = {n+1} := by ext i; simp
    rw [e1,sum_singleton] at eq
    have es := hf.inc.monotone (show n+c ≤ n+c+1 by omega)
    omega

theorem sharp_step (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ) (hi : 1 ≤ i) :
    sharp f c u i ≤ sharp f c u (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_trichotomy i c with h | rfl | h
    · rw [sharp_first h.le,sharp_first h]
      exact hu.inc ⟨hi,h.le⟩ ⟨by omega,h⟩ (by omega)
    · rw [sharp_next hc (show i < i+1 by omega), show i+1-i = 1 by omega,
        show i+1-1 = i by omega, sharp_first (show 1 ≤ i by omega),sharp_first le_rfl]
      exact hu.gap
    · rw [sharp_next hc h,sharp_next hc (show c < i+1 by omega)]
      rw [show i+1-c=i-c+1 by omega]
      refine Nat.add_le_add (ih _ (by omega) (by omega)) ?_
      have hq := hf.convex (i-1)
      rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at hq
      rw [show i+1-1=i by omega]
      omega

theorem sharp_mono (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (hi : 1 ≤ i) (hij : i ≤ j) : sharp f c u i ≤ sharp f c u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (sharp_step hf hc hu (hi.trans hj))

/-- For a party whose maximum is at least c, the sum of its ranked
weights is bounded by the sum of the final c weights up to that maximum. -/
theorem sharp_top (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (ha : A ⊆ people (n+c)) (ht : A.card ≤ c) :
    ∑ i ∈ A, sharp f c u (τ i) ≤ f (n+c) + fee f := by
  rw [← sharp_window hf hc hu n, ← sum_image hu.inj.injOn]
  let B := A.image τ
  let W := Ioc n (n+c)
  have hB : B.card ≤ W.card := by
    simpa [W] using card_image_le.trans ht
  have hd : (B \ W).card ≤ (W \ B).card := by
    have hb := card_sdiff_add_card_inter B W
    have hw := card_sdiff_add_card_inter W B
    rw [inter_comm] at hw
    omega
  apply sum_sdiff_le_sum_sdiff.mp
  apply le_trans (sum_le_card_nsmul (B \ W) (sharp f c u) (sharp f c u (n+1)) ?_)
  · rw [smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [← smul_eq_mul]
    apply card_nsmul_le_sum
    intro i hi
    exact sharp_mono hf hc hu (by omega) (mem_Ioc.mp (mem_sdiff.mp hi).1).1
  · intro i hi
    obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' := mem_Ioc.mp (sharp_rank hu (Nat.le_add_left _ _) (ha hj))
    apply sharp_mono hf hc hu hj'.1
    unfold W at hnot
    rw [mem_Ioc] at hnot
    omega

theorem sharp_outward (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (ha : A ⊆ people n) (ht : legal c A) :
    ∑ i ∈ A, sharp f c u (τ i) ≤ f (top A) + fee f := by
  have hp : A ⊆ people (top A) :=
    fun _ hi => mem_Ioc.mpr ⟨(mem_Ioc.mp (ha hi)).1,member_le hi⟩
  by_cases hs : top A < c
  · apply (sum_le_sum_of_subset hp).trans
    by_cases h2 : 2 ≤ top A
    · exact (sharp_prefix hu h2 hs.le).le
    obtain ⟨i,hi⟩ := ht.1
    have hpos := mem_Ioc.mp (hp hi)
    have h1 : people 1 = {1} := by ext j; simp [people]
    rw [show top A = 1 by omega,h1,sum_singleton,
      sharp_first (hu.small 1 le_rfl (by omega)).2,hu.first]
    unfold fee
    omega
  · have he : top A - c + c = top A := by omega
    have hb := sharp_top hf hc hu (n := top A - c) (by rwa [he]) ht.2
    rwa [he] at hb

theorem sharp_return (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (ha : A ⊆ people n) (ht : legal c A) :
    fee f ≤ f (top A) + ∑ i ∈ A, sharp f c u (τ i) := by
  obtain ⟨i,hi⟩ := ht.1
  have hv : sharp f c u (τ i) ≤ ∑ j ∈ A, sharp f c u (τ j) :=
    single_le_sum (f := fun j => sharp f c u (τ j)) (fun _ _ => Nat.zero_le _) hi
  have hm := hf.inc.monotone (member_le hi)
  apply le_trans _ (Nat.add_le_add hm hv)
  by_cases hs : i ≤ c
  · have hl := (mem_Ioc.mp (ha hi)).1
    rw [sharp_first (hu.small i hl hs).2,add_comm]
    exact hu.ret i hl hs
  · have hl := hu.small 1 le_rfl (by omega)
    have hw := sharp_mono hf hc hu hl.1 (show τ 1 ≤ i by omega)
    rw [sharp_first hl.2,hu.first] at hw
    have h1 := hf.inc.monotone (show 1 ≤ i by omega)
    rw [hu.fixed i (by omega)]
    unfold fee
    omega

theorem sharp_schedule (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (h : Schedule f c (people n) S t) :
    ∑ i ∈ S, sharp f c u (τ i) ≤ t + fee f := by
  induction h with
  | last hs h => exact sharp_outward hf hc hu hs h
  | @step S A B t hs ha fa hb fb _ ih =>
    have h1 := sharp_outward hf hc hu (ha.trans hs) fa
    have h2 := sharp_return hf hc hu (hb.trans sdiff_subset) fb
    have h3 := sum_sdiff (f := fun i => sharp f c u (τ i)) ha
    have d : Disjoint (S \ A) B :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx)
    rw [sum_union d] at ih
    omega

/-- The total ranked weight, less the fixed fee, bounds the optimum
from below for every number of travellers at least c. -/
theorem sharp_lower (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ) (hn : c ≤ n) :
    (∑ i ∈ people n, sharp f c u i) ≤ T f c n + fee f := by
  rw [← sharp_perm hu hn]
  exact sharp_schedule hf hc hu (optimal hc (by omega))


end ConvexTorch

namespace ConvexTorch
open Finset

/-- The fastest traveller takes the last of the first min(c,4) ranks.
The other travellers in this block move down one rank. -/
def sqPerm (c i : ℕ) : ℕ :=
  if i = 1 then min c 4 else if 2 ≤ i ∧ i ≤ min c 4 then i-1 else i

def sqBase (c i : ℕ) : ℕ :=
  if i < min c 4 then (if i = 1 then 5 else 2*i+1)
  else if i = min c 4 then 8 else 2*i-1

/-- Reverse the first min(c,3) ranks, leaving all other labels fixed. -/
def expPerm (c i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ min c 3 then min c 3 + 1 - i else i

def expBase (c i : ℕ) : ℕ :=
  if i = 1 then (if c=2 then 6 else 4)
  else if i = 2 then (if c=2 then 8 else 6)
  else if i = 3 then 8 else 2^(i-1)

theorem sq_label {c i : ℕ} (hc : 2 ≤ c) (hi : 1 ≤ i) :
    sqBase c (sqPerm c i) = if i=1 then 8 else if i=2 then 5 else 2*i-1 := by
  unfold sqPerm sqBase
  split_ifs <;> omega

theorem exp_label {c i : ℕ} (hc : 2 ≤ c) (hi : 1 ≤ i) (hic : i ≤ c) :
    expBase c (expPerm c i) = if i=1 then 8 else if i=2 then 6 else 2^(i-1) := by
  by_cases h : i ≤ 3
  · by_cases h₂ : c = 2
    · subst c; interval_cases i <;> norm_num [expPerm, expBase]
    · have hm : min c 3 = 3 := by omega
      interval_cases i <;> norm_num [expPerm, expBase, hm, h₂]
  · have h' : expPerm c i = i := if_neg (by omega)
    rw [h']
    unfold expBase
    split_ifs <;> omega

private theorem pair_sum (u : ℕ → ℕ) : ∑ i ∈ people 2, u i = u 1 + u 2 := by
  have he : people 2 = {1,2} := by ext i; simp only [people, mem_Ioc,mem_insert,mem_singleton]; omega
  rw [he, sum_insert (by decide), sum_singleton]

theorem sq_sorted {c : ℕ} (hc : 2 ≤ c) :
    SortedBase (fun i => i^2) c (sqBase c) (sqPerm c) := by
  constructor
  · intro i hi j hj hij
    simp only [Set.mem_Icc] at hi hj
    unfold sqBase
    split_ifs <;> omega
  · have he : (c+1)^2 - c^2 = 2*c+1 := by
      rw [show (c+1)^2 = 2*c+1 + c^2 by ring, Nat.add_sub_cancel]
    rw [he]
    unfold sqBase
    split_ifs <;> omega
  · intro i j h
    unfold sqPerm at h
    split_ifs at h <;> omega
  · intro i hi hic
    unfold sqPerm
    split_ifs <;> omega
  · intro i hi
    unfold sqPerm
    split_ifs <;> omega
  · intro m hm hm'
    induction m, hm using Nat.le_induction with
    | base =>
      rw [pair_sum, sq_label hc (by decide), sq_label hc (by decide)]
      norm_num [fee]
    | succ j hj ih =>
      unfold people at *
      rw [sum_Ioc_succ_top (Nat.zero_le j), ih (by omega), sq_label hc (by omega)]
      rw [if_neg (by omega : j+1 ≠ 1), if_neg (by omega : j+1 ≠ 2)]
      rw [show (j+1)^2 = j^2 + 2*j+1 by ring]
      omega
  · rw [sq_label hc (by decide)]
    norm_num
  · intro i hi _
    rw [sq_label hc hi]
    norm_num [fee]
    by_cases h : i ≤ 2
    · interval_cases i <;> norm_num
    · have := Nat.pow_le_pow_left (show 3 ≤ i by omega) 2
      split_ifs <;> omega

private theorem exp_low {c i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) :
    expBase c i ≤ 8 := by
  interval_cases i <;> by_cases h : c=2 <;> norm_num [expBase,h]

private theorem exp_high {c i : ℕ} (hi : 3 < i) :
    expBase c i = 2^(i-1) := by
  unfold expBase
  split_ifs <;> omega

theorem exp_sorted {c : ℕ} (hc : 2 ≤ c) :
    SortedBase (fun i => 2^i) c (expBase c) (expPerm c) := by
  constructor
  · intro i hi j hj hij
    simp only [Set.mem_Icc] at hi hj
    by_cases hj' : j ≤ 3
    · have hi' : i ≤ 3 := by omega
      have hil := hi.1
      have hjl := hj.1
      interval_cases i <;> interval_cases j <;> by_cases h : c=2 <;>
        norm_num [expBase,h]
    · rw [exp_high (by omega : 3 < j)]
      by_cases hi' : i ≤ 3
      · apply (exp_low hi.1 hi').trans
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j-1 by omega)
      · rw [exp_high (by omega : 3 < i)]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  · rw [pow_succ]
    by_cases h : c ≤ 3
    · interval_cases c <;> norm_num [expBase]
    · rw [exp_high (by omega : 3 < c)]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show c-1 ≤ c by omega)
      omega
  · intro i j h
    unfold expPerm at h
    split_ifs at h <;> omega
  · intro i hi hic
    unfold expPerm
    split_ifs <;> omega
  · intro i hi
    exact if_neg (by omega)
  · intro m hm hm'
    induction m, hm using Nat.le_induction with
    | base =>
      rw [pair_sum, exp_label hc (by decide) (by omega), exp_label hc (by decide) (by omega)]
      norm_num [fee]
    | succ j hj ih =>
      unfold people at *
      rw [sum_Ioc_succ_top (Nat.zero_le j), ih (by omega), exp_label hc (by omega) hm']
      rw [if_neg (by omega : j+1 ≠ 1), if_neg (by omega : j+1 ≠ 2), Nat.add_sub_cancel,
          pow_succ]
      omega
  · rw [exp_label hc (by decide) (by omega)]
    norm_num
  · intro i hi hic
    rw [exp_label hc hi hic]
    by_cases h : i ≤ 2
    · interval_cases i <;> norm_num [fee]
    · rw [if_neg (by omega : i ≠ 1), if_neg (by omega : i ≠ 2)]
      have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i-1 by omega)
      have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ i by omega)
      norm_num [fee]
      omega

end ConvexTorch

namespace ConvexTorch
open Finset

def total (f : ℕ → ℕ) (c : ℕ) (u : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ people n, sharp f c u i

variable {f u τ : ℕ → ℕ} {c n r b : ℕ}

theorem total_small (hn : n ≤ c) :
    total f c u n = ∑ i ∈ people n, u i := by
  exact sum_congr rfl fun _ hi => sharp_first ((mem_Ioc.mp hi).2.trans hn)

theorem total_base (hu : SortedBase f c u τ) (hn : n ≤ c) (h2 : 2 ≤ n)
    (hclose : ∀ i, 1 ≤ i → i ≤ n → τ i ≤ n) :
    total f c u n = f n + fee f := by
  rw [total_small hn, ← hu.prefix n h2 hn]
  have hsub : (people n).image τ ⊆ people n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨(hu.small i hi (hi'.trans hn)).1,hclose i hi hi'⟩
  have eq : (people n).image τ = people n :=
    eq_of_subset_of_card_le hsub (card_image_of_injective _ hu.inj).ge
  simpa only [eq] using sum_image (f:=u) (s:=people n) hu.inj.injOn

theorem total_step (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (r : ℕ) :
    total f c u (c+r) = total f c u r + f (c+r) + fee f := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,show total f c u 0 = 0 by simp [total,people],zero_add]
    exact total_base hu le_rfl hc (fun i h h' => (hu.small i h h').2)
  | succ r ih =>
    unfold total people at *
    rw [← Nat.add_assoc, sum_Ioc_succ_top (Nat.zero_le _), ih,
      sum_Ioc_succ_top (Nat.zero_le _), sharp_next hc (show c < c+r+1 by omega),
      show c+r+1-c=r+1 by omega, show c+r+1-1=c+r by omega]
    have := hf.inc (show c+r < c+r+1 by omega)
    omega

theorem pair_upper (hf : Good f) (hc : 2 ≤ c) (hn : 2 ≤ n) :
    T f c (c+n) ≤ T f c n + f (c+n) + fee f := by
  have h := block_general hf.inc le_rfl hc hn
  norm_num [people, sum_Ioc_succ_top] at h
  rw [add_comm c n]
  unfold fee
  omega


/-- Propagate matching schedules once the initial populations, the short
remainders, and the successor of any exceptional population are covered. -/
theorem propagate (hf : Good f) (hc : 2 ≤ c) (hu : SortedBase f c u τ)
    (hb : 2 ≤ b) (hbc : b ≤ c) (E : ℕ → Prop)
    (hsmall : ∀ n, b ≤ n → n ≤ c → T f c n + fee f ≤ total f c u n)
    (hshort : ∀ r, 1 ≤ r → r < b → ¬ E (c+r) →
      T f c (c+r) + fee f ≤ total f c u (c+r))
    (hspecial : ∀ r, E r → T f c (c+r) + fee f ≤ total f c u (c+r))
    (hn : b ≤ n) (hne : ¬ E n) :
    T f c n + fee f ≤ total f c u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnc : n ≤ c
    · exact hsmall n hn hnc
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ n by omega)
    by_cases hr : r < b
    · exact hshort r (by omega) hr hne
    by_cases he : E r
    · exact hspecial r he
    have ih' := ih r (by omega) (by omega) he
    have hupp := pair_upper hf hc (show 2 ≤ r by omega)
    rw [total_step hf hc hu]
    omega

end ConvexTorch

namespace ConvexTorch
open Finset

variable {f : ℕ → ℕ} {c n r i t : ℕ} {A S U : Party}

private lemma top_card_bound (h : A ⊆ people n) : A.card ≤ top A := by
  have h' : A ⊆ people (top A) := fun _ hi =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (h hi)).1, member_le hi⟩
  simpa [people] using card_le_card h'

private lemma time_at (hf : StrictMono f) (h : Schedule f c U S t) (hi : i ∈ S) :
    f i ≤ t := by
  induction h with
  | last => exact hf.monotone (member_le hi)
  | @step S A B t _ _ _ _ _ _ ih =>
    by_cases hm : i ∈ A
    · exact (hf.monotone (member_le hm)).trans (by omega)
    · exact (ih (mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩))).trans (by omega)

private lemma time_card (hf : StrictMono f) (h : Schedule f c (people n) S t)
    (hs : S.Nonempty) : f S.card ≤ t := by
  have hu : S ⊆ people n := by cases h <;> assumption
  obtain ⟨k,hk,hm⟩ := exists_max_image S id hs
  exact (hf.monotone ((top_card_bound hu).trans (top_le hm))).trans (time_at hf h hk)

private lemma time_party (hf : StrictMono f) (h : A ⊆ people n) (ha : A.Nonempty) :
    f 1 ≤ f (top A) :=
  hf.monotone ((card_pos.mpr ha).trans_le (top_card_bound h))

private lemma time_extra (hf : StrictMono f) (h : Schedule f c (people n) S t)
    (hs : c < S.card) (hi : i ∈ S) : f i + 2*f 1 ≤ t := by
  cases h with
  | last _ h => exact False.elim (not_le.mpr hs h.2)
  | @step _ A B t hu ha fa hb fb tail =>
    have ha' := time_party hf (ha.trans hu) fa.1
    have hb' := time_party hf (hb.trans sdiff_subset) fb.1
    by_cases hia : i ∈ A
    · have ht := hf.monotone (member_le hia)
      obtain ⟨b,hbm⟩ := fb.1
      have hbpos : 1 ≤ b := (mem_Ioc.mp (mem_sdiff.mp (hb hbm)).1).1
      have ht' := (hf.monotone hbpos).trans (time_at hf tail (mem_union_right _ hbm))
      omega
    · have ht := time_at hf tail (mem_union_left _ (mem_sdiff.mpr ⟨hi,hia⟩))
      omega

/-- Everyone crosses together when the capacity permits. -/
theorem small_exact (hf : StrictMono f) (hn : 1 ≤ n) (hc : n ≤ c) : T f c n = f n := by
  have hne : (people n).Nonempty := ⟨n,mem_Ioc.mpr ⟨hn,le_rfl⟩⟩
  have hleg : legal c (people n) := ⟨hne,by simpa [people] using hc⟩
  have hsch : Schedule f c (people n) (people n) (f (top (people n))) :=
    .last (by rfl) hleg
  apply le_antisymm
  · exact (T_le hsch).trans (hf.monotone (top_le fun _ hi => (mem_Ioc.mp hi).2))
  · apply le_csInf (s := {t | Schedule f c (people n) (people n) t}) ⟨_,hsch⟩
    exact fun _ h => time_at hf h (mem_Ioc.mpr ⟨hn,le_rfl⟩)

/-- Send the slowest c−1 with person 1, who returns for the remaining r. -/
theorem sweep_upper (hf : StrictMono f) (hr : 1 ≤ r) (hc : r < c) :
    T f c (c+r) ≤ f (c+r) + f 1 + f (r+1) := by
  let A : Party := insert 1 (Ioc (r+1) (c+r))
  have hsub : A ⊆ people (c+r) := by
    intro i hi
    simp only [A,mem_insert,people,mem_Ioc] at *
    omega
  have he : (people (c+r) \ A) ∪ {1} = people (r+1) := by
    ext i
    simp only [A,people,mem_insert,mem_Ioc,mem_union,mem_singleton,mem_sdiff]
    omega
  have hsch : Schedule f c (people (c+r)) (people (c+r))
      (f (top A) + f (top {1}) + f (top (people (r+1)))) := by
    refine .step (A:=A) (B:={1}) (by rfl) hsub ?_ ?_ (single_legal (by omega) _) ?_
    · refine ⟨⟨1,mem_insert_self _ _⟩,(card_insert_le _ _).trans ?_⟩
      rw [Nat.card_Ioc]
      omega
    · simp [people,A]; omega
    · rw [he]
      exact .last (people_mono (by omega))
        ⟨⟨1,mem_Ioc.mpr (by omega)⟩,by simp [people]; omega⟩
  apply (T_le hsch).trans
  rw [show top {1} = 1 by simp [top]]
  exact Nat.add_le_add (Nat.add_le_add_right
    (hf.monotone (top_le fun _ hi => (mem_Ioc.mp (hsub hi)).2)) _)
    (hf.monotone (top_le fun _ hi => (mem_Ioc.mp hi).2))

/-- With just one extra person beyond capacity, a two-outward-trip solution
must send at least two people on both trips. Further trips cannot save time. -/
theorem doubling_exception (hc : 2 ≤ c) :
    T (fun i => 2^i) c (c+1) = 2^(c+1) + 6 := by
  let f : ℕ → ℕ := fun i => 2^i
  have hf : StrictMono f := fun _ _ h => Nat.pow_lt_pow_right (by decide) h
  have h1 : f 1 = 2 := rfl
  have h2 : f 2 = 4 := rfl
  change T f c (c+1) = f (c+1) + 6
  apply le_antisymm
  · have hu := sweep_upper (r:=1) hf le_rfl hc
    omega
  · suffices ∀ t, Schedule f c (people (c+1)) (people (c+1)) t → f (c+1) + 6 ≤ t from
      this _ (optimal hc (by omega))
    intro t h
    have hcard : (people (c+1)).card = c+1 := by simp [people]
    have hi : c+1 ∈ people (c+1) := mem_Ioc.mpr ⟨by omega,le_rfl⟩
    cases h with
    | last _ ha => have := ha.2; omega
    | @step _ A B t _ ha fa hb fb tail =>
      let U := people (c+1)
      let S := (U \ A) ∪ B
      have hd : Disjoint (U \ A) B :=
        disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hb h2)).2 h1
      have hS : S.card = c+1 - A.card + B.card := by
        rw [show S = (U \ A) ∪ B from rfl, card_union_of_disjoint hd,
          card_sdiff_of_subset ha,hcard]
      have hA := fa.2
      have hB := card_pos.mpr fb.1
      have hs : 2 ≤ S.card := by omega
      have hbr := time_party hf (hb.trans sdiff_subset) fb.1
      by_cases hia : c+1 ∈ A
      · have hia' := hf.monotone (member_le hia)
        have htail := (hf.monotone hs).trans (time_card hf tail (card_pos.mp (by
          omega)))
        omega
      · have hem : c+1 ∈ S := mem_union_left _ (mem_sdiff.mpr ⟨hi,hia⟩)
        by_cases hsz : 2 ≤ A.card
        · have hia' := hf.monotone (hsz.trans (top_card_bound ha))
          have ht := time_at hf tail hem
          omega
        · have ht := time_extra hf tail (show c < S.card by omega) hem
          have hia' := time_party hf ha fa.1
          omega

/-- Two outward parties share the fastest pair by transporting the three
fastest together before a full crossing by the c slowest people. -/
theorem doubling_special (hc : 3 ≤ c) :
    T (fun i => 2^i) c (2*c+1) ≤ 2^(2*c+1) + 2^(c+1) + 14 := by
  let f : ℕ → ℕ := fun i => 2^i
  have hf : StrictMono f := fun _ _ h => Nat.pow_lt_pow_right (by decide) h
  let U := people (2*c+1)
  let H := people 3
  let A : Party := Ioc (c+1) (2*c+1)
  let S := (U \ H) ∪ {1}
  let R := (S \ A) ∪ {2}
  have ha : A ⊆ S := by
    intro i hi
    simp only [A,S,U,H,people,mem_Ioc,mem_union,mem_sdiff,mem_singleton] at hi ⊢
    omega
  have hr : R = (people (c+1)).erase 3 := by
    ext i
    simp only [R,S,A,H,U,people,mem_union,mem_sdiff,mem_Ioc,mem_singleton,mem_erase]
    omega
  have hs : S ⊆ U := by
    intro i hi
    simp only [S,H,U,people,mem_union,mem_sdiff,mem_Ioc,mem_singleton] at hi ⊢
    omega
  have hsch : Schedule f c U U
      (f (top H) + f (top {1}) + (f (top A) + f (top {2}) + f (top R))) := by
    refine .step (A:=H) (B:={1}) (by rfl) (people_mono (by omega)) ?_ ?_
      (single_legal (by omega) _) ?_
    · exact ⟨⟨1,mem_Ioc.mpr (by omega)⟩,by simpa [H,people] using hc⟩
    · simp [H,U,people]
    · refine .step (S:=S) (A:=A) (B:={2}) hs ha ?_ ?_
        (single_legal (by omega) _) ?_
      · refine ⟨⟨2*c+1,mem_Ioc.mpr (by omega)⟩,?_⟩
        simp [A]; omega
      · simp [S,H,U,people]; omega
      · change Schedule f c U R _
        refine .last ?_ ?_
        · rw [hr]
          exact (erase_subset _ _).trans (people_mono (by omega))
        · rw [hr]
          refine ⟨⟨1,mem_erase.mpr ⟨by decide,mem_Ioc.mpr (by omega)⟩⟩,?_⟩
          rw [card_erase_of_mem (show 3 ∈ people (c+1) from mem_Ioc.mpr (by omega : 0 < 3 ∧ 3 ≤ c+1))]
          simp [people]
  have hH : top H ≤ 3 := top_le fun _ hi => (mem_Ioc.mp hi).2
  have hA : top A ≤ 2*c+1 := top_le fun _ hi => (mem_Ioc.mp hi).2
  have hR : top R ≤ c+1 := by
    rw [hr]
    exact top_le fun _ hi => (mem_Ioc.mp (mem_erase.mp hi).2).2
  have h1 : f (top {1}) = 2 := by simp [f,top]
  have h2 : f (top {2}) = 4 := by simp [f,top]
  have h3 : f 3 = 8 := rfl
  change T f c (2*c+1) ≤ f (2*c+1) + f (c+1) + 14
  apply (T_le hsch).trans
  have := hf.monotone hH
  have := hf.monotone hA
  have := hf.monotone hR
  omega

end ConvexTorch

namespace ConvexTorch
open Finset

variable {c n r : ℕ}

theorem sq_short (hc : 2 ≤ c) (hr : 1 ≤ r) (hb : r < min c 4) :
    total (fun i => i^2) c (sqBase c) r = 1 + (r+1)^2 := by
  rw [total_small (show r ≤ c by omega)]
  have h3 : r ≤ 3 := by omega
  interval_cases r <;>
    norm_num [people,sum_Ioc_succ_top,sqBase] <;> split_ifs <;> omega

theorem square_tight (hc : 2 ≤ c) (hn : min c 4 ≤ n) :
    T (fun i => i^2) c n + 9 = total (fun i => i^2) c (sqBase c) n := by
  have hf := good_power (d:=2) le_rfl
  have hu := sq_sorted hc
  have hsmall (m : ℕ) (hb : min c 4 ≤ m) (hm : m ≤ c) :
      T (fun i => i^2) c m + fee (fun i => i^2) = total (fun i => i^2) c (sqBase c) m := by
    rw [small_exact hf.inc (by omega) hm,total_base hu hm (by omega)]
    intro i hi him
    unfold sqPerm
    split_ifs <;> omega
  apply le_antisymm
  · refine propagate hf hc hu (b:=min c 4) (by omega) (by omega) (fun _ => False)
      (fun m hb hm => (hsmall m hb hm).le) ?_ (fun _ h => h.elim) hn id
    intro r hr hb _
    rw [total_step hf hc hu,sq_short hc hr hb]
    have ht := sweep_upper hf.inc hr (show r < c by omega)
    norm_num at ht ⊢
    omega
  · rcases le_total c n with h|h
    · exact sharp_lower hf hc hu h
    · exact (hsmall n hn h).ge

/-- Exact crossing cost increment for squares. -/
theorem squares_all (hc : 2 ≤ c) (hn : min c 4 ≤ n) :
    T (fun i => i^2) c (n+c) = T (fun i => i^2) c n + (n+c)^2 + 9 := by
  have he := square_tight hc (show min c 4 ≤ c+n by omega)
  rw [total_step (good_power le_rfl) hc (sq_sorted hc), ← square_tight hc hn,add_comm c n] at he
  norm_num [fee] at he
  omega

theorem exp_short (hc : 2 ≤ c) (hr : 1 ≤ r) (hb : r < min c 3) :
    total (fun i => 2^i) c (expBase c) r =
      if 3 ≤ c ∧ r = 1 then 4 else 2 + 2^(r+1) := by
  rw [total_small (show r ≤ c by omega)]
  have h2 : r ≤ 2 := by omega
  interval_cases r <;> norm_num [people,sum_Ioc_succ_top,expBase] <;> split_ifs <;> omega

theorem doubling_tight (hc : 2 ≤ c) (hn : min c 3 ≤ n) (hne : ¬(3 ≤ c ∧ n = c+1)) :
    T (fun i => 2^i) c n + 10 = total (fun i => 2^i) c (expBase c) n := by
  have hf := good_exponential (b:=2) le_rfl
  have hu := exp_sorted hc
  have hsmall (m : ℕ) (hb : min c 3 ≤ m) (hm : m ≤ c) :
      T (fun i => 2^i) c m + fee (fun i => 2^i) = total (fun i => 2^i) c (expBase c) m := by
    rw [small_exact hf.inc (by omega) hm,total_base hu hm (by omega)]
    intro i hi him
    unfold expPerm
    split_ifs <;> omega
  apply le_antisymm
  · refine propagate hf hc hu (b:=min c 3) (by omega) (by omega) (fun m => 3 ≤ c ∧ m = c+1)
      (fun m hb hm => (hsmall m hb hm).le) ?_ ?_ hn hne
    · intro r hr hb he
      rw [total_step hf hc hu, exp_short hc hr hb,if_neg (by omega)]
      have ht := sweep_upper hf.inc hr (show r < c by omega)
      omega
    · rintro _ ⟨hc',rfl⟩
      rw [total_step hf hc hu,total_step hf hc hu,exp_short hc le_rfl (by omega),
        if_pos (by omega),show c+(c+1) = 2*c+1 by omega]
      have ht := doubling_special hc'
      norm_num [fee]
      omega
  · rcases le_total c n with h|h
    · exact sharp_lower hf hc hu h
    · exact (hsmall n hn h).ge

/-- Exact increment for powers of two, including the single smaller fee. -/
theorem twos_all (hc : 2 ≤ c) (hn : min c 3 ≤ n) :
    T (fun i => 2^i) c (n+c) = T (fun i => 2^i) c n + 2^(n+c) +
      (if 3 ≤ c ∧ n = c+1 then 8 else 10) := by
  have hu := exp_sorted hc
  have hf := good_exponential (b:=2) le_rfl
  have he := doubling_tight hc (show min c 3 ≤ c+n by omega) (by omega)
  rw [total_step hf hc hu,add_comm c n] at he
  norm_num [fee] at he
  split
  · rename_i hs
    obtain ⟨hc',rfl⟩ := hs
    rw [total_step hf hc hu,exp_short hc le_rfl (by omega),if_pos (by omega)] at he
    rw [doubling_exception hc]
    norm_num [fee] at he
    omega
  · rename_i h
    rw [← doubling_tight hc hn h] at he
    omega

theorem squares_initial (hc : 2 ≤ c) (hr : 1 ≤ r) (hb : r < min c 4) :
    T (fun i => i^2) c (c+r) = (c+r)^2 + 1 + (r+1)^2 := by
  have he := square_tight hc (show min c 4 ≤ c+r by omega)
  rw [total_step (good_power le_rfl) hc (sq_sorted hc),sq_short hc hr hb] at he
  norm_num [fee] at he
  omega

theorem twos_initial (hc : 2 ≤ c) (hr : 1 ≤ r) (hb : r < min c 3) :
    T (fun i => 2^i) c (c+r) = 2^(c+r) + 2 + 2^(r+1) := by
  by_cases h : r = 1
  · subst r
    rw [doubling_exception hc]
    ring
  have he := doubling_tight hc (show min c 3 ≤ c+r by omega) (by omega)
  rw [total_step (good_exponential le_rfl) hc (exp_sorted hc),exp_short hc hr hb,if_neg (by omega)] at he
  norm_num [fee] at he
  omega

end ConvexTorch

/-! ## Exact block recurrences for faster growth -/

namespace ConvexTorch
open Finset

variable {f : ℕ → ℕ} {c n : ℕ}

/-- If the third time is at least triple the second, it suffices to
interchange the first two labels to put the prices in sorted order. -/
def fastPrice (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 1 then f 1 + f 2 else if i = 2 then 2*f 2 else f i - f (i-1)

def fastRank (i : ℕ) : ℕ := if i = 1 then 2 else if i = 2 then 1 else i

theorem fast_sorted (hf : Good f) (h3 : 3*f 2 ≤ f 3) (hc : 2 ≤ c) :
    SortedBase f c (fastPrice f) fastRank := by
  have rising : Monotone (fun i => f (i+1) - f i) := by
    apply monotone_nat_of_le_succ
    intro i
    have := hf.convex i
    change f (i+1) - f i ≤ f (i+2) - f (i+1)
    omega
  have hdiff (i : ℕ) (hi : 3 ≤ i) : 2*f 2 ≤ f i - f (i-1) := by
    have h : f 3 - f 2 ≤ f (i-1+1) - f (i-1) := rising (show 2 ≤ i-1 by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    omega
  have h12 := hf.inc (show 1 < 2 by omega)
  have mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : fastPrice f i ≤ fastPrice f j := by
    by_cases hj : 3 ≤ j
    · have hd := hdiff j hj
      have h : f (i-1+1) - f (i-1) ≤ f (j-1+1) - f (j-1) :=
        rising (Nat.sub_le_sub_right hij 1)
      rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel (hi.trans hij)] at h
      unfold fastPrice
      split_ifs <;> omega
    · unfold fastPrice
      split_ifs <;> omega
  constructor
  · exact fun i hi j _ hij => mono i j hi.1 hij
  · have h := mono c (c+1) (by omega) (Nat.le_succ c)
    have he : fastPrice f (c+1) = f (c+1)-f c := by unfold fastPrice; split_ifs <;> first | rfl | omega
    rw [he] at h
    exact h.trans (Nat.le_add_left _ _)
  · intro i j h
    unfold fastRank at h
    split_ifs at h <;> omega
  · intro i _ _
    unfold fastRank
    split_ifs <;> omega
  · intro i _
    unfold fastRank
    split_ifs <;> omega
  · intro m hm _
    induction m, hm using Nat.le_induction with
    | base =>
      norm_num [people, sum_Ioc_succ_top, fee, fastRank, fastPrice]
      omega
    | succ i hi ih =>
      have h : fastPrice f (fastRank (i+1)) = f (i+1) - f i := by
        unfold fastRank fastPrice
        split_ifs <;> first | rfl | omega
      unfold people at *
      rw [sum_Ioc_succ_top (Nat.zero_le _),ih (by omega),h]
      have := hf.inc (show i < i+1 by omega)
      omega
  · rfl
  · intro i hi _
    by_cases hi' : 3 ≤ i
    · have := hdiff i hi'
      have := hf.inc.monotone (show 1 ≤ i by omega)
      unfold fee fastPrice fastRank
      split_ifs <;> omega
    · interval_cases i <;> norm_num [fee, fastPrice, fastRank] <;> omega

theorem fast_tight (hf : Good f) (h3 : 3*f 2 ≤ f 3) (hc : 2 ≤ c)
    (hn : 2 ≤ n) : T f c n + fee f = total f c (fastPrice f) n := by
  have hu := fast_sorted hf h3 hc
  have hsmall (m : ℕ) (hb : 2 ≤ m) (hm : m ≤ c) :
      T f c m + fee f = total f c (fastPrice f) m := by
    rw [small_exact hf.inc (by omega) hm,total_base hu hm hb]
    intro i _ _
    unfold fastRank
    split_ifs <;> omega
  apply le_antisymm
  · refine propagate hf hc hu le_rfl hc (fun _ => False)
      (fun m hb hm => (hsmall m hb hm).le) ?_ (fun _ h => h.elim) hn id
    intro r hr hb _
    have he : r = 1 := by omega
    subst r
    rw [total_step hf hc hu,total_small (show 1 ≤ c by omega)]
    have hupp := sweep_upper hf.inc le_rfl (show 1 < c by omega)
    rw [show (1 : ℕ) + 1 = 2 by rfl] at hupp
    have hp : people 1 = {1} := by ext i; simp [people]
    rw [hp,sum_singleton,show fastPrice f 1 = f 1 + f 2 by rfl]
    omega
  · rcases le_total c n with h|h
    · exact sharp_lower hf hc hu h
    · exact (hsmall n hn h).ge

/-- For fast growth the recurrence holds from the two-person remainder. -/
theorem fast_recurrence (hf : Good f) (h3 : 3*f 2 ≤ f 3) (hc : 2 ≤ c)
    (hn : 2 ≤ n) : T f c (n+c) = T f c n + f (n+c) + fee f := by
  have h := fast_tight hf h3 hc (show 2 ≤ c+n by omega)
  rw [total_step hf hc (fast_sorted hf h3 hc),← fast_tight hf h3 hc hn, add_comm c n] at h
  omega

theorem fast_start (hf : Good f) (h3 : 3*f 2 ≤ f 3) (hc : 2 ≤ c) :
    T f c (c+1) = f (c+1) + f 1 + f 2 := by
  have h := fast_tight hf h3 hc (show 2 ≤ c+1 by omega)
  have hp : people 1 = {1} := by ext i; simp [people]
  rw [total_step hf hc (fast_sorted hf h3 hc),total_small (show 1 ≤ c by omega),
    hp,sum_singleton,show fastPrice f 1 = f 1 + f 2 by rfl] at h
  omega

theorem fast_power {d : ℕ} (hd : 3 ≤ d) : 3*2^d ≤ 3^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ,pow_succ]; omega

theorem fast_exponential {b : ℕ} (hb : 3 ≤ b) : 3*b^2 ≤ b^3 := by
  rw [pow_succ' b 2]
  exact Nat.mul_le_mul_right _ hb

theorem power_all {d : ℕ} (hd : 3 ≤ d) (hc : 2 ≤ c) (hn : 2 ≤ n) :
    T (fun i => i^d) c (n+c) = T (fun i => i^d) c n + (n+c)^d + (1+2*2^d) := by
  simpa [fee] using fast_recurrence (good_power (d:=d) (by omega)) (fast_power hd) hc hn

theorem exponential_all {b : ℕ} (hb : 3 ≤ b) (hc : 2 ≤ c) (hn : 2 ≤ n) :
    T (fun i => b^i) c (n+c) = T (fun i => b^i) c n + b^(n+c) + (b+2*b^2) := by
  simpa [fee] using fast_recurrence (good_exponential (b:=b) (by omega))
    (fast_exponential hb) hc hn

theorem power_initial {d : ℕ} (hd : 3 ≤ d) (hc : 2 ≤ c) :
    T (fun i => i^d) c (c+1) = (c+1)^d + 1 + 2^d := by
  simpa using fast_start (good_power (d:=d) (by omega)) (fast_power hd) hc

theorem exponential_initial {b : ℕ} (hb : 3 ≤ b) (hc : 2 ≤ c) :
    T (fun i => b^i) c (c+1) = b^(c+1) + b + b^2 := by
  simpa using fast_start (good_exponential (b:=b) (by omega)) (fast_exponential hb) hc

end ConvexTorch

/-!
# An executable optimum for integral powers and exponentials

The two main results below state that the computed number is the
duration of an actual schedule, and every schedule costs at least as much.
The functions are intended for n ≥ 1, c ≥ 2 and d,a ≥ 2.
-/

namespace ConvexTorch

def evaluateCost (f : ℕ → ℕ) (c b : ℕ) (extra : ℕ → ℕ) (n : ℕ) : ℕ :=
  if _ : 0 < c ∧ c < n then
    if n-c < b then f n + f 1 + f (n-c+1)
    else evaluateCost f c b extra (n-c) + f n + extra (n-c)
  else f n
termination_by n
decreasing_by omega

def powerCost (d c n : ℕ) :=
  evaluateCost (fun i => i^d) c (if d = 2 then min c 4 else 2)
    (fun _ => 1+2*2^d) n

def exponentialCost (a c n : ℕ) :=
  evaluateCost (fun i => a^i) c (if a = 2 then min c 3 else 2)
    (fun r => if a = 2 ∧ 3 ≤ c ∧ r = c+1 then 8 else a+2*a^2) n

/-- A feasible cost with no strictly cheaper schedule. -/
def IsOptimum (f : ℕ → ℕ) (c n v : ℕ) : Prop :=
  Schedule f c (people n) (people n) v ∧
    ∀ w, Schedule f c (people n) (people n) w → v ≤ w

theorem evaluate_correct {f : ℕ → ℕ} {c n b : ℕ} {extra : ℕ → ℕ}
    (hf : StrictMono f) (hc : 2 ≤ c)
    (hshort : ∀ r, 1 ≤ r → r < b → T f c (c+r) = f (c+r) + f 1 + f (r+1))
    (hstep : ∀ r, b ≤ r → T f c (r+c) = T f c r + f (r+c) + extra r)
    (hn : 1 ≤ n) : IsOptimum f c n (evaluateCost f c b extra n) := by
  suffices T f c n = evaluateCost f c b extra n by
    rw [← this]
    exact ⟨optimal hc hn,fun _ h => T_le h⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [evaluateCost]
    split
    · rename_i hcn
      have h₁ : c+(n-c) = n := by omega
      have h₂ : n-c+c = n := by omega
      split
      · rename_i hr
        simpa only [h₁] using hshort (n-c) (by omega) hr
      · rename_i hr
        have he := hstep (n-c) (by omega)
        rwa [h₂,ih (n-c) (by omega) (by omega)] at he
    · exact small_exact hf hn (by omega)

theorem powerCost_optimal {c n d : ℕ} (hd : 2 ≤ d) (hc : 2 ≤ c) (hn : 1 ≤ n) :
    IsOptimum (fun i => i^d) c n (powerCost d c n) := by
  unfold powerCost
  apply evaluate_correct (good_power hd).inc hc _ _ hn
  · intro r hr hr'
    split at hr'
    · subst d
      exact squares_initial hc hr hr'
    · have : r = 1 := by omega
      subst r
      simpa using power_initial (d:=d) (by omega) hc
  · intro r hr
    split at hr
    · subst d
      exact squares_all hc hr
    · exact power_all (by omega) hc hr

theorem exponentialCost_optimal {c n a : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hn : 1 ≤ n) :
    IsOptimum (fun i => a^i) c n (exponentialCost a c n) := by
  unfold exponentialCost
  apply evaluate_correct (good_exponential ha).inc hc _ _ hn
  · intro r hr hr'
    split at hr'
    · subst a
      exact twos_initial hc hr hr'
    · have : r = 1 := by omega
      subst r
      simpa using exponential_initial (b:=a) (by omega) hc
  · intro r hr
    split at hr
    · subst a
      simpa using twos_all hc hr
    · rename_i h
      simpa [h] using exponential_all (b:=a) (by omega) hc hr

example : exponentialCost 2 4 9 = 558 := by decide +kernel
example : powerCost 2 4 13 = 298 := by decide +kernel

end ConvexTorch


#print axioms ConvexTorch.outward
#print axioms ConvexTorch.back
#print axioms ConvexTorch.total_bound
#print axioms ConvexTorch.recurrence
#print axioms ConvexTorch.block_general
#print axioms ConvexTorch.any_schedule
#print axioms ConvexTorch.arbitrary_times
#print axioms ConvexTorch.exists_recurrence
#print axioms ConvexTorch.cheapest_id
#print axioms ConvexTorch.recurrence_power
#print axioms ConvexTorch.recurrence_exponential
#print axioms ConvexTorch.recurrence_squares
#print axioms ConvexTorch.recurrence_twos
#print axioms ConvexTorch.sharp_window
#print axioms ConvexTorch.sharp_lower
#print axioms ConvexTorch.small_exact
#print axioms ConvexTorch.squares_all
#print axioms ConvexTorch.squares_initial
#print axioms ConvexTorch.twos_all
#print axioms ConvexTorch.twos_initial
#print axioms ConvexTorch.fast_start
#print axioms ConvexTorch.fast_recurrence
#print axioms ConvexTorch.power_all
#print axioms ConvexTorch.power_initial
#print axioms ConvexTorch.exponential_all
#print axioms ConvexTorch.exponential_initial
#print axioms ConvexTorch.powerCost_optimal
#print axioms ConvexTorch.exponentialCost_optimal
