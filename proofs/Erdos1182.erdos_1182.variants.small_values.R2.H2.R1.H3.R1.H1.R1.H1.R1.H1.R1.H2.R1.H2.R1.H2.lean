import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @Polymath45
-- H2 := ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →     (∀ v, (univ.filter (C.Adj v)).card≤9) →     (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →     (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →     (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤2) →     (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ 2≤((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card) →     (∀ (S : Finset (Fin 21)) (x : Fin 3 ↪ Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) →       (∀ i, x i∉S) →       (1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2) →       (1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2) →       (S.filter (C.Adj (x 2))).card=3 →       2≤(S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card →       ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2)) →       ((S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨        (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card=0 ∨        2≤(S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card) → False) →     ¬(∃ (S:Finset (Fin 21)) (u v:Fin 21), S.card=8 ∧ C.IsIndepSet (S:Set (Fin 21)) ∧       u∉S ∧ v∉S ∧ u≠v ∧ (S.filter (C.Adj u)).card≤2 ∧ (S.filter (C.Adj v)).card≤2 ∧       Disjoint (S.filter (C.Adj u)) (S.filter (C.Adj v))) →     ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ


/-!
Let S be an independent eight-set with two low vertices r and s. Each has
two neighbors in S. Indeed, a singleton attachment could be exchanged for
its outside vertex to produce two disjoint low supports. Mark two points
a and b in S so that the supports are either both {a,b} or {a,t} and {b,t}
for a third point t. Let F be the other six points, and put Z = {t} in
the latter case or the empty set in the former.

The other eleven vertices all have at least three neighbors in S.
Assume the requested copy does not exist. For an edge on these eleven,
tabulate the two supports in F, sorting on their incidence bits. The
single-edge table forces a unique endpoint x adjacent to both a,b. Write
y for the other endpoint. Removing x and y leaves nine vertices, which
must contain another edge. Apply the same orientation to that edge.
A four-bit enumeration for this pair forces the support of y to be
exactly the three points of F outside Z and the support of x.

Thus on a path of length two the two unmarked endpoints of the oriented
edges have the same three-point support. Both ways of orienting such a
path give explicit copies. Hence the graph on the remaining eleven
vertices is a matching with isolated vertices, which has a final copy.

The incidence sorting from the earlier 23-vertex method is
generalized here to two disjoint pairs of supports. All finite tables
are verified by kernel reduction. Each witness uses eleven base-16
digits, one image per label. The theorem does not need the extra
restriction on triples of low and medium vertices.
-/
open Finset SimpleGraph
open scoped Classical

namespace FourRows

abbrev Layout := List Nat

def bit (k i : Nat) : Nat := (k.testBit i).toNat

def layouts : Nat → Nat → Nat → Nat → Nat → Nat → List Layout
  | 0, _, a, b, r, s => if a+b+r+s = 0 then [[]] else []
  | n+1, cap, a, b, r, s =>
    if n+1 < a+b ∨ n+1 < r+s then [] else
    (List.range (cap+1)).flatMap fun k =>
      if bit k 3 ≤ a ∧ bit k 2 ≤ b ∧ bit k 1 ≤ r ∧ bit k 0 ≤ s ∧ bit k 1 + bit k 0 ≤ 1 then
        (layouts n k (a - bit k 3) (b - bit k 2) (r - bit k 1) (s - bit k 0)).map (k :: ·)
      else []

end FourRows
namespace FourRows

def index {n : Nat} (hn : 0 < n) (code i : Nat) : Fin n :=
  ⟨((code >>> (4*i)) % 16) % n,Nat.mod_lt _ hn⟩

abbrev Valid {n : Nat} (hn : 0 < n) (d mask : Nat) (allow : Nat → Nat → Bool)
    (code : Nat) : Prop :=
  ∀ i j : Fin d, i < j → index hn code i.val ≠ index hn code j.val ∧
    (mask.testBit (i.val*d+j.val) = false →
      allow (min (index hn code i.val).val (index hn code j.val).val)
        (max (index hn code i.val).val (index hn code j.val).val) = false)

end FourRows
namespace MarkedPair

open FourRows

abbrev mask : Nat := 158495020111019088292975255562

abbrev Profile := Nat × Nat × Layout

def batch (a b r s : Nat) : List Profile :=
  (layouts 6 10 a b r s).map (fun l => (a,b,l))

def single : List Profile :=
  (List.range 5).flatMap fun u =>
    (List.range 5).flatMap fun v => batch (u+2) (v+2) 0 0

def double : List Profile :=
  (List.range 3).flatMap fun i =>
    (List.range 3).flatMap fun j =>
      (List.range 3).flatMap fun k =>
        (List.range 3).flatMap fun t => batch (i+1) (j+3) (k+1) (t+3)

def col (l : Layout) (i : Nat) := l[i]?.getD 0

def marked (z i j : Nat) : Bool :=
  if j = 8 then decide (i = 6 ∨ i = z ∨ (i = 7 ∧ z = 6))
  else decide (i = 7 ∨ i = z)

def touch (l : Layout) (z p q i j : Nat) : Bool :=
  if j < 10 then marked z i j
  else if i < 6 then (col l i).testBit (13-j)
  else decide ((if i = 6 then p else q) = j-9 ∨ (p=3 ∧ j=10))

def edge (l : Layout) (z p q i j : Nat) : Bool :=
  if j < 8 then false else
  if i < 8 then touch l z p q i j else
  if p ≠ 3 ∧ i = 8 ∧ j = 11 then false else
  decide (∀ k : Fin 8, touch l z p q k.val i = true → touch l z p q k.val j = false)

abbrev Good (l : Layout) (b z : Nat) : Prop :=
  b = 3 ∧ ∀ i : Fin 6,
    ((col l i.val).testBit 2 = true ↔ (col l i.val).testBit 3 = false ∧ i.val ≠ z)

abbrev Possible (a b p q : Nat) : Prop :=
  (p = q → p = 0) ∧ 3 ≤ a + (if p = 1 ∨ q = 1 then 1 else 0) ∧
    3 ≤ b + (if p = 2 ∨ q = 2 then 1 else 0)

abbrev CheckOne (r : Profile) (n : Nat) : Prop :=
  ∀ p q : Fin 3, Possible r.1 r.2.1 p.val q.val →
    ∀ z : Fin 7, Valid (n:=12) (by decide) 11 mask (edge r.2.2 z.val p.val q.val)
      ((n >>> (44*(21*p.val+7*q.val+z.val))) % 2^44)

abbrev CheckTwo (r : Profile) (n : Nat) : Prop :=
  ∀ z : Fin 7, Good r.2.2 r.2.1 z.val ∨
    Valid (n:=14) (by decide) 11 mask (edge r.2.2 z.val 3 3)
      ((n >>> (44*z.val)) % 2^44)

abbrev CheckedOne (s : List (Profile × Nat)) : Prop := ∀ p ∈ s, CheckOne p.1 p.2
abbrev CheckedTwo (s : List (Profile × Nat)) : Prop := ∀ p ∈ s, CheckTwo p.1 p.2

theorem bothOne {s t} (h : CheckedOne s) (k : CheckedOne t) : CheckedOne (s ++ t) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

theorem bothTwo {s t} (h : CheckedTwo s) (k : CheckedTwo t) : CheckedTwo (s ++ t) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

def partOne0 : List (Profile × Nat) :=
  [((2,2,[8, 8, 4, 4, 0, 0]),0x541a0326978432795861a0532794861a0541972b6038541973b6028543860a7219543861a720900000000000000000000000000000000000000000000000000000000000000000000000000000541a0327968410368592b7510368492b7541862b7039541863b7029543970a6218543971a62080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartOne0 : CheckedOne partOne0 := by decide +kernel

def partOne1 : List (Profile × Nat) :=
  [((2,3,[8, 8, 4, 4, 4, 0]),0x541a0326978432795861a0532794861a0542793861a0543792861a0543860a7219543861a720900000000000000000000000000000000000000000000000000000000000000000000000000000541a0327968432685971a0532684971a0542683971a0543682971a0543970a6218543971a620800000000000000000000000000000000000000000000000000000000000000000000000000000541a0327968432685971a0513b2796048514b2796038514b3796028543970a6218543971a620800000000000000000000000000000000000000000000000000000000000000000000000000000541a0326978432795861a0513b2796048514b2796038514b3796028543860a7219543861a720900000000000000000000000000000000000000000000000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartOne1 : CheckedOne partOne1 := by decide +kernel

def partOne2 : List (Profile × Nat) :=
  [((2,4,[8, 8, 4, 4, 4, 4]),0x541a0326978432795861a0532794861a0542793861a0543792861a0543860a7219543861a720900000000000000000000000000000000000000000000000000000000000000000000000000000541a0327968432685971a0532684971a0542683971a0543682971a0543970a6218543971a620800000000000000000000000000000000000000000000000000000000000000000000000000000541a0327968432685971a0532684971a0542683971a0543682971a0543970a6218543971a620800000000000000000000000000000000000000000000000000000000000000000000000000000541a0326978432795861a0532794861a0542793861a0543792861a0543860a7219543861a720900000000000000000000000000000000000000000000000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartOne2 : CheckedOne partOne2 := by decide +kernel

def partOne3 : List (Profile × Nat) :=
  [((3,2,[8, 8, 8, 4, 4, 0]),0x524b3107968210685974b3521973b6048521974b6038543168290a7543268190a7543268091a7524b3107968210685974b3521973b6048521974b6038541a0796328542a0796318542a1796308524b3106978210468593b7521863b7049521864b7039510468293b7520468193b7521468093b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524b3106978210468593b7521863b7049521864b7039541a0796328542a0796318542a17963080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartOne3 : CheckedOne partOne3 := by decide +kernel

def partOne4 : List (Profile × Nat) :=
  [((3,3,[8, 8, 8, 4, 4, 4]),0x549786231a0210479583b6210579483b6210579384b6543168290a7543268190a7543268091a7219687504b3210479583b6210579483b6210579384b6541a0796328542a0796318542a1796308549687231a0210468593b7210568493b7210568394b7543179280a6543279180a6543279081a600000000000000000000000000000000000000000000000000000000000000000000000000000549687231a0214b3796058215b3796048215b4796038543179280a6543279180a6543279081a6219786504b3210468593b7210568493b7210568394b7541a0796328542a0796318542a1796308549786231a0214b3796058215b3796048215b4796038543168290a7543268190a7543268091a7217968504b3214b3796058215b3796048215b4796038541a0796328542a0796318542a1796308)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartOne4 : CheckedOne partOne4 := by decide +kernel

def partOne5 : List (Profile × Nat) :=
  [((4,2,[8, 8, 8, 8, 4, 4]),0x325b4107968321974b6058321975b6048210683975b4310682975b4320681975b4321680975b4325b4107968321974b6058321975b6048579386241a0579286341a0579186342a0579086342a1325b4106978321864b7059321865b7049210568394b7310568294b7320568194b7321568094b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000325b4106978321864b7059321865b7049210568394b7310568294b7320568194b7321568094b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartOne5 : CheckedOne partOne5 := by decide +kernel

def tableOne := ((partOne0 ++ (partOne1 ++ partOne2)) ++ (partOne3 ++ (partOne4 ++ partOne5)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sameOne : tableOne.map Prod.fst = single := by decide +kernel

theorem allOne : CheckedOne tableOne := (bothOne (bothOne hpartOne0 (bothOne hpartOne1 hpartOne2)) (bothOne hpartOne3 (bothOne hpartOne4 hpartOne5)))

theorem coveredOne {r : Profile} (hr : r ∈ single) : ∃ n, CheckOne r n := by
  rw [← sameOne] at hr
  obtain ⟨⟨r',n⟩,hn,h⟩ := List.mem_map.mp hr
  subst r
  exact ⟨n,allOne _ hn⟩

def partTwo0 : List (Profile × Nat) :=
  [((1,3,[8, 5, 5, 4, 2, 1]),0x532914c086a321c40a5968532910a6c48542b17960384097865d3b14097865d3b2532914c6a08),
   ((1,3,[8, 5, 5, 5, 2, 0]),0x532914c086a321c40a5968532910a6c485409786d2b15409786d3b15409786d3b2532914c6a08),
   ((1,3,[8, 6, 5, 4, 1, 1]),0x543921c086a432c10a5968532c10a4968542b17960380975864d3b1543b29780c6543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo0 : CheckedTwo partTwo0 := by decide +kernel

def partTwo3 : List (Profile × Nat) :=
  [((1,3,[8, 6, 5, 5, 1, 0]),0x543921c086a432c10a5968532c10a49685097864d1b25097864d1b3543b29780c6543921c6a08),
   ((1,3,[9, 5, 4, 4, 2, 1]),0x532914c086a321c40a5968532910a6c48542b1796038543b17960284975860d3b2435d19782a6),
   ((1,3,[9, 5, 5, 4, 2, 0]),0x532914c086a321c40a5968532910a6c48542b17960385497863d0b15497863d0b2542d19783a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo3 : CheckedTwo partTwo3 := by decide +kernel

def partTwo6 : List (Profile × Nat) :=
  [((1,3,[9, 6, 4, 4, 1, 1]),0x543921c086a432c10a5968532c10a4968542b1796038543b1796028543b29780c6325d49781a6),
   ((1,3,[9, 6, 5, 4, 1, 0]),0x543921c086a432c10a5968532c10a4968542b17960385974860d3b1543b29780c6534d29781a6),
   ((1,3,[9, 6, 5, 5, 0, 0]),0x543921c086a432c10a5968532c10a49685497861d0b25497861d0b3543b29780c6543d29781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo6 : CheckedTwo partTwo6 := by decide +kernel

def partTwo9 : List (Profile × Nat) :=
  [((1,3,[10, 5, 4, 4, 1, 1]),0x54392180c6a43219580c6a53219480c6a542b1796038543b17960280975864d3b254392187c6a),
   ((1,3,[10, 5, 5, 4, 1, 0]),0x54392180c6a43219580c6a53219480c6a542b17960385097864d3b15097864d3b254392187c6a),
   ((1,3,[10, 5, 5, 5, 0, 0]),0x54392180c6a43219580c6a53219480c6a5409786d2b15409786d3b15409786d3b254392187c6a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo9 : CheckedTwo partTwo9 := by decide +kernel

def partTwo12 : List (Profile × Nat) :=
  [((1,3,[8, 5, 5, 5, 2, 1]),0x532914c086a321c40a5968532910a6c48542b1796038543b1796028543b2796018532914c6a08),
   ((1,3,[8, 6, 5, 5, 1, 1]),0x543921c086a432c10a5968532c10a4968542b1796038543b1796028543b29780c6543921c6a08),
   ((1,3,[9, 5, 5, 4, 2, 1]),0x532914c086a321c40a5968532910a6c48542b1796038543b1796028543b2796018532914c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo12 : CheckedTwo partTwo12 := by decide +kernel

def partTwo15 : List (Profile × Nat) :=
  [((1,3,[9, 5, 5, 5, 2, 0]),0x532914c086a321c40a5968532910a6c48542b1796038543b1796028543b2796018532914c6a08),
   ((1,3,[9, 6, 5, 4, 1, 1]),0x543921c086a432c10a5968532c10a4968542b1796038543b1796028543b29780c6543921c6a08),
   ((1,3,[9, 6, 5, 5, 1, 0]),0x543921c086a432c10a5968532c10a4968542b1796038543b1796028543b29780c6543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo15 : CheckedTwo partTwo15 := by decide +kernel

def partTwo18 : List (Profile × Nat) :=
  [((1,3,[10, 5, 5, 4, 1, 1]),0x54392180c6a43219580c6a53219480c6a542b1796038543b1796028543b279601854392187c6a),
   ((1,3,[10, 5, 5, 5, 1, 0]),0x54392180c6a43219580c6a53219480c6a542b1796038543b1796028543b279601854392187c6a),
   ((1,3,[9, 5, 5, 5, 2, 1]),0x532914c086a321c40a5968532910a6c48542b1796038543b1796028543b2796018532914c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo18 : CheckedTwo partTwo18 := by decide +kernel

def partTwo21 : List (Profile × Nat) :=
  [((1,3,[9, 6, 5, 5, 1, 1]),0x543921c086a432c10a5968532c10a4968542b1796038543b1796028543b29780c6543921c6a08),
   ((1,3,[10, 5, 5, 5, 1, 1]),0x54392180c6a43219580c6a53219480c6a542b1796038543b1796028543b279601854392187c6a),
   ((1,3,[8, 5, 5, 5, 2, 2]),0x543210a7968321a04c6958321a05c69485409786d2b15409786d3b15409786d3b2325c4196a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo21 : CheckedTwo partTwo21 := by decide +kernel

def partTwo24 : List (Profile × Nat) :=
  [((1,3,[8, 6, 5, 5, 2, 1]),0x543210a7968413d2796058532a01c69484097865d1b24097865d1b3543b2796018534c1296a08),
   ((1,3,[8, 6, 6, 5, 1, 1]),0x543210a7968214d3796058215d37960480975864d2b1543b1796028543b2796018542c1396a08),
   ((1,3,[9, 5, 5, 4, 2, 2]),0x543210a7968321a04c6958321a05c6948542b17960385497863d0b15497863d0b2542d19783a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo24 : CheckedTwo partTwo24 := by decide +kernel

def partTwo27 : List (Profile × Nat) :=
  [((1,3,[9, 6, 5, 4, 2, 1]),0x543210a7968432d0796158532a01c6948542b17960384975860d3b1543b2796018435d29781a6),
   ((1,3,[9, 6, 5, 5, 2, 0]),0x543210a7968324c10a5968532a01c69485497861d0b25497861d0b3543b2796018543d29781a6),
   ((1,3,[9, 6, 6, 4, 1, 1]),0x543210a7968324d0796158325d0796148542b1796038543b1796028543b2796018325d49781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo27 : CheckedTwo partTwo27 := by decide +kernel

def partTwo30 : List (Profile × Nat) :=
  [((1,3,[9, 6, 6, 5, 1, 0]),0x543210a7968432c10a5968523d07961485974860d2b1543b1796028543b2796018524d39781a6),
   ((1,3,[10, 5, 5, 4, 2, 1]),0x543210a7968432d17960585327986c1a0542b17960384097865d3b14097865d3b2532914c786a),
   ((1,3,[10, 5, 5, 5, 2, 0]),0x543210a7968395824c016a5327986c1a05409786d2b15409786d3b15409786d3b2532914c786a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo30 : CheckedTwo partTwo30 := by decide +kernel

def partTwo33 : List (Profile × Nat) :=
  [((1,3,[10, 6, 5, 4, 1, 1]),0x543210a7968314d2796058315d2796048542b17960380975864d3b1543b2796018543921c786a),
   ((1,3,[10, 6, 5, 5, 1, 0]),0x543210a7968495831c026a513d27960485097864d1b25097864d1b3543b2796018543921c786a),
   ((1,3,[9, 5, 5, 5, 2, 2]),0x543210a7968321a04c6958321a05c6948542b1796038543b1796028543b27960185487a6392d1)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo33 : CheckedTwo partTwo33 := by decide +kernel

def partTwo36 : List (Profile × Nat) :=
  [((1,3,[9, 6, 5, 5, 2, 1]),0x543210a7968324c10a5968532a01c6948542b1796038543b1796028543b27960184187a6593d2),
   ((1,3,[9, 6, 6, 5, 1, 1]),0x543210a7968432c10a5968532c10a4968542b1796038543b1796028543b27960182187a6594d3),
   ((1,3,[10, 5, 5, 5, 2, 1]),0x543210a7968395824c016a5327986c1a0542b1796038543b1796028543b2796018532914c786a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo36 : CheckedTwo partTwo36 := by decide +kernel

def partTwo39 : List (Profile × Nat) :=
  [((1,3,[10, 6, 5, 5, 1, 1]),0x543210a7968495831c026a594831c026a542b1796038543b1796028543b2796018543921c786a),
   ((1,3,[9, 6, 5, 5, 2, 2]),0x543210a796830a629584c130a629485c15497861d0b25497861d0b3543b2796018543d29781a6),
   ((1,3,[9, 6, 6, 5, 2, 1]),0x543210a7968423d079615850a639482c14975860d2b1543b1796028543b2796018425d39781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo39 : CheckedTwo partTwo39 := by decide +kernel

def partTwo42 : List (Profile × Nat) :=
  [((1,3,[9, 6, 6, 6, 1, 1]),0x543210a7968324d0796158325d0796148542b1796038543b1796028543b2796018325d49781a6),
   ((1,3,[10, 5, 5, 5, 2, 2]),0x543210a79683217986a4c03217986a5c05409786d2b15409786d3b15409786d3b23217986a5c4),
   ((1,3,[10, 6, 5, 5, 2, 1]),0x543210a7968413d27960585327986a1c04097865d1b24097865d1b3543b27960185327986a4c1)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo42 : CheckedTwo partTwo42 := by decide +kernel

def partTwo45 : List (Profile × Nat) :=
  [((1,3,[10, 6, 6, 5, 1, 1]),0x543210a7968214d3796058215d37960480975864d2b1543b1796028543b27960185437986a2c1),
   ((1,4,[8, 5, 5, 5, 4, 2]),0x432915c086a432910a6c58321c50a4968421c50a3968431c50a2968432c50a1968432915c6a08),
   ((1,4,[8, 6, 5, 5, 4, 1]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo45 : CheckedTwo partTwo45 := by decide +kernel

def partTwo48 : List (Profile × Nat) :=
  [((1,4,[8, 6, 5, 5, 5, 0]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08),
   ((1,4,[9, 5, 5, 4, 4, 2]),0x432915c086a432910a6c58321c50a4968421c50a3968431c50a2968432c50a1968542d19783a6),
   ((1,4,[9, 6, 5, 4, 4, 1]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18435d29781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo48 : CheckedTwo partTwo48 := by decide +kernel

def partTwo51 : List (Profile × Nat) :=
  [((1,4,[9, 6, 5, 5, 4, 0]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543d29781a6),
   ((1,4,[10, 5, 5, 4, 4, 1]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a),
   ((1,4,[10, 5, 5, 5, 4, 0]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo51 : CheckedTwo partTwo51 := by decide +kernel

def partTwo54 : List (Profile × Nat) :=
  [((1,4,[8, 5, 5, 5, 5, 2]),0x432915c086a432910a6c58321c50a4968421c50a3968431c50a2968432c50a1968432915c6a08),
   ((1,4,[8, 6, 5, 5, 5, 1]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08),
   ((1,4,[9, 5, 5, 5, 4, 2]),0x432915c086a432910a6c58321c50a4968421c50a3968431c50a2968432c50a1968432915c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo54 : CheckedTwo partTwo54 := by decide +kernel

def partTwo57 : List (Profile × Nat) :=
  [((1,4,[9, 6, 5, 5, 4, 1]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08),
   ((1,4,[9, 6, 5, 5, 5, 0]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08),
   ((1,4,[10, 5, 5, 5, 4, 1]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo57 : CheckedTwo partTwo57 := by decide +kernel

def partTwo60 : List (Profile × Nat) :=
  [((1,4,[10, 5, 5, 5, 5, 0]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a),
   ((1,4,[9, 5, 5, 5, 5, 2]),0x432915c086a432910a6c58321c50a4968421c50a3968431c50a2968432c50a1968432915c6a08),
   ((1,4,[9, 6, 5, 5, 5, 1]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo60 : CheckedTwo partTwo60 := by decide +kernel

def partTwo63 : List (Profile × Nat) :=
  [((1,4,[10, 5, 5, 5, 5, 1]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a),
   ((1,4,[8, 6, 5, 5, 5, 2]),0x543210a7968432a01c6958513d2796048514d2796038514d3796028579186403b2435c1296a08),
   ((1,4,[8, 6, 6, 5, 5, 1]),0x543210a7968214d3796058215d3796048215d4796038579286403b1579186403b2542c1396a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo63 : CheckedTwo partTwo63 := by decide +kernel

def partTwo66 : List (Profile × Nat) :=
  [((1,4,[9, 6, 5, 5, 4, 2]),0x543210a7968432a01c6958579486302b1542d0796138543d0796128579186403b2543d29781a6),
   ((1,4,[9, 6, 6, 5, 4, 1]),0x543210a7968423d0796158579486302b1425d0796138579286403b1579186403b2425d39781a6),
   ((1,4,[9, 6, 6, 5, 5, 0]),0x543210a7968432c10a5968523d0796148524d0796138579286403b1579186403b2524d39781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo66 : CheckedTwo partTwo66 := by decide +kernel

def partTwo69 : List (Profile × Nat) :=
  [((1,4,[10, 5, 5, 5, 4, 2]),0x543210a79684327986c1a0579486302b1542d1796038543d1796028543d2796018432915c786a),
   ((1,4,[10, 6, 5, 5, 4, 1]),0x543210a7968413d2796058579486302b1415d2796038415d3796028579186403b2543921c786a),
   ((1,4,[10, 6, 5, 5, 5, 0]),0x543210a7968495831c026a513d2796048514d2796038514d3796028579186403b2543921c786a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo69 : CheckedTwo partTwo69 := by decide +kernel

def partTwo72 : List (Profile × Nat) :=
  [((1,4,[9, 6, 5, 5, 5, 2]),0x543210a7968432a01c6958579486302b1579386402b1579286403b1579186403b25187a6493d2),
   ((1,4,[9, 6, 6, 5, 5, 1]),0x543210a7968432c10a5968579486302b1579386402b1579286403b1579186403b22187a6594d3),
   ((1,4,[10, 5, 5, 5, 5, 2]),0x543210a79684327986c1a0579486302b1579386402b1579286403b1579186403b2432915c786a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo72 : CheckedTwo partTwo72 := by decide +kernel

def partTwo75 : List (Profile × Nat) :=
  [((1,4,[10, 6, 5, 5, 5, 1]),0x543210a7968495831c026a579486302b1579386402b1579286403b1579186403b2543921c786a),
   ((1,4,[9, 6, 6, 5, 5, 2]),0x543210a796840a639582c1523d0796148524d0796138579286403b1579186403b2524d39781a6),
   ((1,4,[9, 6, 6, 6, 5, 1]),0x543210a7968324d0796158325d0796148579386402b1579286403b1579186403b2325d49781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo75 : CheckedTwo partTwo75 := by decide +kernel

def partTwo78 : List (Profile × Nat) :=
  [((1,4,[10, 6, 5, 5, 5, 2]),0x543210a79684327986a1c0513d2796048514d2796038514d3796028579186403b24327986a5c1),
   ((1,4,[10, 6, 6, 5, 5, 1]),0x543210a7968214d3796058215d3796048215d4796038579286403b1579186403b25437986a2c1),
   ((1,5,[8, 6, 5, 5, 5, 4]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo78 : CheckedTwo partTwo78 := by decide +kernel

def partTwo81 : List (Profile × Nat) :=
  [((1,5,[9, 6, 5, 5, 4, 4]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543d29781a6),
   ((1,5,[10, 5, 5, 5, 4, 4]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a),
   ((1,5,[8, 6, 5, 5, 5, 5]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo81 : CheckedTwo partTwo81 := by decide +kernel

def partTwo84 : List (Profile × Nat) :=
  [((1,5,[9, 6, 5, 5, 5, 4]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08),
   ((1,5,[10, 5, 5, 5, 5, 4]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a),
   ((1,5,[9, 6, 5, 5, 5, 5]),0x543921c086a432c10a5968532c10a4968542c10a3968543c10a2968543920a6c18543921c6a08)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo84 : CheckedTwo partTwo84 := by decide +kernel

def partTwo87 : List (Profile × Nat) :=
  [((1,5,[10, 5, 5, 5, 5, 5]),0x54392180c6a43219580c6a53219480c6a54219380c6a54319280c6a54329180c6a54392187c6a),
   ((1,5,[8, 6, 6, 5, 5, 5]),0x543210a7968214d3796058215d3796048215d4796038543a01c6928543a02c6918542c1396a08),
   ((1,5,[9, 6, 6, 5, 5, 4]),0x543210a7968432c10a5968523d0796148524d0796138543a01c6928543a02c6918524d39781a6)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo87 : CheckedTwo partTwo87 := by decide +kernel

def partTwo90 : List (Profile × Nat) :=
  [((1,5,[10, 6, 5, 5, 5, 4]),0x543210a7968495831c026a513d2796048514d2796038514d37960285437986c2a0543921c786a),
   ((1,5,[9, 6, 6, 5, 5, 5]),0x543210a7968432c10a5968532c10a4968542c10a3968543a01c6928543a02c69182187a6594d3),
   ((1,5,[10, 6, 5, 5, 5, 5]),0x543210a7968495831c026a594831c026a593841c026a592841c036a5437986c2a0543921c786a)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo90 : CheckedTwo partTwo90 := by decide +kernel

def partTwo93 : List (Profile × Nat) :=
  [((1,5,[9, 6, 6, 6, 5, 5]),0x543210a7968324d0796158325d079614850a649382c150a649283c150a649183c2325d49781a6),
   ((1,5,[10, 6, 6, 5, 5, 5]),0x543210a7968214d3796058215d3796048215d47960385437986a1c05437986a2c05437986a2c1),
   ((2,3,[8, 8, 5, 5, 5, 2]),0x432105c7968000000000005109786d3b25109786d4b25109786d4b3432c50a6918432c51a6908)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo93 : CheckedTwo partTwo93 := by decide +kernel

def partTwo96 : List (Profile × Nat) :=
  [((2,3,[8, 8, 6, 5, 5, 1]),0x543102c7968000000000001097865d2b31097865d2b4514b39780c6543c20a6918543c21a6908),
   ((2,3,[9, 8, 5, 5, 4, 2]),0x432105c796800000000000513b27960485197864d0b25197864d0b3432c50a6918543d2796108),
   ((2,3,[9, 8, 6, 5, 4, 1]),0x543102c796800000000000513b27960481975860d4b2514b39780c6543c20a6918425d3796108)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo96 : CheckedTwo partTwo96 := by decide +kernel

def partTwo99 : List (Profile × Nat) :=
  [((2,3,[9, 8, 6, 5, 5, 0]),0x543102c7968000000000005197862d0b35197862d0b4514b39780c6543c20a6918524d3796108),
   ((2,3,[9, 9, 5, 4, 4, 2]),0x432105c796800000000000513b2796048514b27960385971860d4b3542d0796318542d1796308),
   ((2,3,[9, 9, 6, 4, 4, 1]),0x543102c796800000000000513b2796048514b2796038514b39780c6435d0796218435d1796208)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo99 : CheckedTwo partTwo99 := by decide +kernel

def partTwo102 : List (Profile × Nat) :=
  [((2,3,[9, 9, 6, 5, 4, 0]),0x543102c796800000000000513b27960485971860d4b2514b39780c6543d0796218543d1796208),
   ((2,3,[10, 8, 5, 5, 4, 1]),0x543210c796800000000000513b27960481097865d4b21097865d4b35437986c2a0543921a786c),
   ((2,3,[10, 8, 5, 5, 5, 0]),0x543210c7968000000000005109786d3b25109786d4b25109786d4b35437986c2a0543921a786c)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo102 : CheckedTwo partTwo102 := by decide +kernel

def partTwo105 : List (Profile × Nat) :=
  [((2,3,[10, 9, 5, 4, 4, 1]),0x543210c796800000000000513b2796048514b27960380975861d4b3435d2796018543921a786c),
   ((2,3,[10, 9, 5, 5, 4, 0]),0x543210c796800000000000513b27960485097864d1b25097864d1b3543d2796018543921a786c),
   ((2,3,[9, 8, 5, 5, 5, 2]),0x432105c796800000000000513b2796048514b2796038514b3796028432c50a6918432c51a6908)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo105 : CheckedTwo partTwo105 := by decide +kernel

def partTwo108 : List (Profile × Nat) :=
  [((2,3,[9, 8, 6, 5, 5, 1]),0x543102c796800000000000513b2796048514b2796038514b39780c6543c20a6918543c21a6908),
   ((2,3,[9, 9, 5, 5, 4, 2]),0x432105c796800000000000513b2796048514b2796038514b3796028432c50a6918432c51a6908),
   ((2,3,[9, 9, 6, 5, 4, 1]),0x543102c796800000000000513b2796048514b2796038514b39780c6543c20a6918543c21a6908)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo108 : CheckedTwo partTwo108 := by decide +kernel

def partTwo111 : List (Profile × Nat) :=
  [((2,3,[9, 9, 6, 5, 5, 0]),0x543102c796800000000000513b2796048514b2796038514b39780c6543c20a6918543c21a6908),
   ((2,3,[10, 8, 5, 5, 5, 1]),0x543210c796800000000000513b2796048514b2796038514b37960285437986c2a0543921a786c),
   ((2,3,[10, 9, 5, 5, 4, 1]),0x543210c796800000000000513b2796048514b2796038514b37960285437986c2a0543921a786c)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo111 : CheckedTwo partTwo111 := by decide +kernel

def partTwo114 : List (Profile × Nat) :=
  [((2,3,[10, 9, 5, 5, 5, 0]),0x543210c796800000000000513b2796048514b2796038514b37960285437986c2a0543921a786c),
   ((2,3,[9, 9, 5, 5, 5, 2]),0x432105c796800000000000513b2796048514b2796038514b3796028432c50a6918432c51a6908),
   ((2,3,[9, 9, 6, 5, 5, 1]),0x543102c796800000000000513b2796048514b2796038514b39780c6543c20a6918543c21a6908)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo114 : CheckedTwo partTwo114 := by decide +kernel

def partTwo117 : List (Profile × Nat) :=
  [((2,3,[10, 9, 5, 5, 5, 1]),0x543210c796800000000000513b2796048514b2796038514b37960285437986c2a0543921a786c),
   ((2,3,[9, 8, 6, 5, 5, 2]),0x541a0327968000000000005197862d0b35197862d0b4514b3796028435c20a6918524d3796108),
   ((2,3,[9, 8, 6, 6, 5, 1]),0x541a0327968000000000001975860d3b2514b2796038514b3796028543c20a6918325d4796108)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo117 : CheckedTwo partTwo117 := by decide +kernel

def partTwo120 : List (Profile × Nat) :=
  [((2,3,[9, 9, 6, 5, 4, 2]),0x541a032796800000000000513b27960485971860d4b2514b3796028543d0796218543d1796208),
   ((2,3,[9, 9, 6, 6, 4, 1]),0x541a032796800000000000513b2796048514b2796038514b3796028435d0796218435d1796208),
   ((2,3,[9, 9, 6, 6, 5, 0]),0x541a0327968000000000005971860d3b2514b2796038514b3796028534d0796218534d1796208)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo120 : CheckedTwo partTwo120 := by decide +kernel

def partTwo123 : List (Profile × Nat) :=
  [((2,3,[10, 8, 5, 5, 5, 2]),0x541a0327968000000000005109786d3b25109786d4b25109786d4b34327986a5c0432c51a7968),
   ((2,3,[10, 8, 6, 5, 5, 1]),0x541a0327968000000000001097865d2b31097865d2b4514b37960285437986a2c0543c21a7968),
   ((2,3,[10, 9, 5, 5, 4, 2]),0x541a032796800000000000513b27960485097864d1b25097864d1b3543d2796018432c51a7968)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo123 : CheckedTwo partTwo123 := by decide +kernel

def partTwo126 : List (Profile × Nat) :=
  [((2,3,[10, 9, 6, 5, 4, 1]),0x541a032796800000000000513b27960480975861d4b2514b3796028425d3796018543c21a7968),
   ((2,3,[10, 9, 6, 5, 5, 0]),0x541a0327968000000000005097862d1b35097862d1b4514b3796028524d3796018543c21a7968),
   ((2,3,[10, 10, 5, 5, 4, 1]),0x541a032796800000000000513b27960481097865d4b21097865d4b35437986c2a05437986c2a1)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo126 : CheckedTwo partTwo126 := by decide +kernel

def partTwo129 : List (Profile × Nat) :=
  [((2,3,[10, 10, 5, 5, 5, 0]),0x541a0327968000000000005109786d3b25109786d4b25109786d4b35437986c2a05437986c2a1),
   ((2,3,[9, 9, 6, 5, 5, 2]),0x541a032796800000000000513b2796048514b2796038514b3796028579186423d0579086423d1),
   ((2,3,[9, 9, 6, 6, 5, 1]),0x541a032796800000000000513b2796048514b2796038514b3796028379186524d0379086524d1)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo129 : CheckedTwo partTwo129 := by decide +kernel

def partTwo132 : List (Profile × Nat) :=
  [((2,3,[10, 9, 5, 5, 5, 2]),0x541a032796800000000000513b2796048514b2796038514b3796028579186403d2432c51a7968),
   ((2,3,[10, 9, 6, 5, 5, 1]),0x541a032796800000000000513b2796048514b2796038514b3796028279186504d3543c21a7968),
   ((2,3,[10, 10, 5, 5, 5, 1]),0x541a032796800000000000513b2796048514b2796038514b37960285437986c2a05437986c2a1)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo132 : CheckedTwo partTwo132 := by decide +kernel

def partTwo135 : List (Profile × Nat) :=
  [((2,3,[9, 9, 6, 6, 5, 2]),0x541a0327968000000000005971860d3b2514b2796038514b3796028534d0796218534d1796208),
   ((2,3,[9, 9, 6, 6, 6, 1]),0x541a032796800000000000513b2796048514b2796038514b3796028435d0796218435d1796208),
   ((2,3,[10, 9, 6, 5, 5, 2]),0x541a0327968000000000005097862d1b35097862d1b4514b3796028524d3796018435c21a7968)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo135 : CheckedTwo partTwo135 := by decide +kernel

def partTwo138 : List (Profile × Nat) :=
  [((2,3,[10, 9, 6, 6, 5, 1]),0x541a0327968000000000000975861d3b2514b2796038514b3796028325d4796018543c21a7968),
   ((2,3,[10, 10, 5, 5, 5, 2]),0x541a0327968000000000005109786d3b25109786d4b25109786d4b34327986a5c04327986a5c1),
   ((2,3,[10, 10, 6, 5, 5, 1]),0x541a0327968000000000001097865d2b31097865d2b4514b37960285437986a2c05437986a2c1)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo138 : CheckedTwo partTwo138 := by decide +kernel

def partTwo141 : List (Profile × Nat) :=
  [((2,4,[8, 8, 6, 5, 5, 5]),0x543102c7968214d3796058215d3796048215d47960381087c6594b3543c20a6918543c21a6908),
   ((2,4,[9, 8, 6, 5, 5, 4]),0x543102c7968179586403b2523d0796148524d07961381087c6594b3543c20a6918524d3796108),
   ((2,4,[9, 9, 6, 5, 4, 4]),0x543102c7968179586403b2179486503b2541d07962381087c6594b3543d0796218543d1796208)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo141 : CheckedTwo partTwo141 := by decide +kernel

def partTwo144 : List (Profile × Nat) :=
  [((2,4,[10, 8, 5, 5, 5, 4]),0x543210c7968179586403b2513d2796048514d2796038514d37960285437986c2a0543921a786c),
   ((2,4,[10, 9, 5, 5, 4, 4]),0x543210c7968179586403b2179486503b2542d1796038543d1796028543d2796018543921a786c),
   ((2,4,[9, 8, 6, 5, 5, 5]),0x543102c7968179586403b2179486503b2179386504b21087c6594b3543c20a6918543c21a6908)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo144 : CheckedTwo partTwo144 := by decide +kernel

def partTwo147 : List (Profile × Nat) :=
  [((2,4,[9, 9, 6, 5, 5, 4]),0x543102c7968179586403b2179486503b2179386504b21087c6594b3543c20a6918543c21a6908),
   ((2,4,[10, 8, 5, 5, 5, 5]),0x543210c7968179586403b2179486503b2179386504b2179286504b35437986c2a0543921a786c),
   ((2,4,[10, 9, 5, 5, 5, 4]),0x543210c7968179586403b2179486503b2179386504b2179286504b35437986c2a0543921a786c)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo147 : CheckedTwo partTwo147 := by decide +kernel

def partTwo150 : List (Profile × Nat) :=
  [((2,4,[9, 9, 6, 5, 5, 5]),0x543102c7968179586403b2179486503b2179386504b21087c6594b3543c20a6918543c21a6908),
   ((2,4,[10, 9, 5, 5, 5, 5]),0x543210c7968179586403b2179486503b2179386504b2179286504b35437986c2a0543921a786c),
   ((2,4,[9, 8, 6, 6, 5, 5]),0x541a0327968324d0796158325d0796148179386504b2179286504b3543c20a6918325d4796108)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo150 : CheckedTwo partTwo150 := by decide +kernel

def partTwo153 : List (Profile × Nat) :=
  [((2,4,[9, 9, 6, 6, 5, 4]),0x541a0327968179586403b2531d0796248179386504b2179286504b3534d0796218534d1796208),
   ((2,4,[10, 8, 6, 5, 5, 5]),0x541a0327968214d3796058215d3796048215d4796038179286504b35437986a2c0543c21a7968),
   ((2,4,[10, 9, 6, 5, 5, 4]),0x541a0327968179586403b2523d1796048524d1796038179286504b3524d3796018543c21a7968)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo153 : CheckedTwo partTwo153 := by decide +kernel

def partTwo156 : List (Profile × Nat) :=
  [((2,4,[10, 10, 5, 5, 5, 4]),0x541a0327968179586403b2513d2796048514d2796038514d37960285437986c2a05437986c2a1),
   ((2,4,[9, 9, 6, 6, 5, 5]),0x541a0327968179586403b2179486503b2179386504b2179286504b3379186524d0379086524d1),
   ((2,4,[10, 9, 6, 5, 5, 5]),0x541a0327968179586403b2179486503b2179386504b2179286504b3279186504d3543c21a7968)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo156 : CheckedTwo partTwo156 := by decide +kernel

def partTwo159 : List (Profile × Nat) :=
  [((2,4,[10, 10, 5, 5, 5, 5]),0x541a0327968179586403b2179486503b2179386504b2179286504b35437986c2a05437986c2a1),
   ((2,4,[9, 9, 6, 6, 6, 5]),0x541a0327968431d0796258179486503b2179386504b2179286504b3435d0796218435d1796208),
   ((2,4,[10, 9, 6, 6, 5, 5]),0x541a0327968324d1796058325d1796048179386504b2179286504b3325d4796018543c21a7968)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo159 : CheckedTwo partTwo159 := by decide +kernel

def partTwo162 : List (Profile × Nat) :=
  [((2,4,[10, 10, 6, 5, 5, 5]),0x541a0327968214d3796058215d3796048215d4796038179286504b35437986a2c05437986a2c1),
   ((3,3,[9, 8, 8, 6, 5, 5]),0x2197863d0b42197863d0b5215b49780c6000000000000000000000000000000000),
   ((3,3,[9, 9, 8, 6, 5, 4]),0x214b37960582971860d5b3215b49780c6000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo162 : CheckedTwo partTwo162 := by decide +kernel

def partTwo165 : List (Profile × Nat) :=
  [((3,3,[9, 9, 9, 6, 4, 4]),0x214b3796058215b3796048215b49780c6000000000000000000000000000000000),
   ((3,3,[10, 8, 8, 5, 5, 5]),0x2109786d4b32109786d5b32109786d5b4000000000000000000000000000000000),
   ((3,3,[10, 9, 8, 5, 5, 4]),0x214b37960582097865d1b32097865d1b4000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo165 : CheckedTwo partTwo165 := by decide +kernel

def partTwo168 : List (Profile × Nat) :=
  [((3,3,[10, 9, 9, 5, 4, 4]),0x214b3796058215b37960480972861d5b4000000000000000000000000000000000),
   ((3,3,[9, 9, 8, 6, 5, 5]),0x214b3796058215b3796048215b49780c6000000000000000000000000000000000),
   ((3,3,[9, 9, 9, 6, 5, 4]),0x214b3796058215b3796048215b49780c6000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo168 : CheckedTwo partTwo168 := by decide +kernel

def partTwo171 : List (Profile × Nat) :=
  [((3,3,[10, 9, 8, 5, 5, 5]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[10, 9, 9, 5, 5, 4]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[9, 9, 9, 6, 5, 5]),0x214b3796058215b3796048215b49780c6000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo171 : CheckedTwo partTwo171 := by decide +kernel

def partTwo174 : List (Profile × Nat) :=
  [((3,3,[10, 9, 9, 5, 5, 5]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[9, 9, 8, 6, 6, 5]),0x2971860d4b3215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[9, 9, 9, 6, 6, 4]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo174 : CheckedTwo partTwo174 := by decide +kernel

def partTwo177 : List (Profile × Nat) :=
  [((3,3,[10, 9, 8, 6, 5, 5]),0x2097863d1b42097863d1b5215b4796038000000000000000000000000000000000),
   ((3,3,[10, 9, 9, 6, 5, 4]),0x214b37960580972861d5b3215b4796038000000000000000000000000000000000),
   ((3,3,[10, 10, 8, 5, 5, 5]),0x2109786d4b32109786d5b32109786d5b4000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo177 : CheckedTwo partTwo177 := by decide +kernel

def partTwo180 : List (Profile × Nat) :=
  [((3,3,[10, 10, 9, 5, 5, 4]),0x214b37960581097865d2b31097865d2b4000000000000000000000000000000000),
   ((3,3,[9, 9, 9, 6, 6, 5]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[10, 9, 9, 6, 5, 5]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo180 : CheckedTwo partTwo180 := by decide +kernel

def partTwo183 : List (Profile × Nat) :=
  [((3,3,[10, 10, 9, 5, 5, 5]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[9, 9, 9, 6, 6, 6]),0x214b3796058215b3796048215b4796038000000000000000000000000000000000),
   ((3,3,[10, 9, 9, 6, 6, 5]),0x972861d4b3215b3796048215b4796038000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo183 : CheckedTwo partTwo183 := by decide +kernel

def partTwo186 : List (Profile × Nat) :=
  [((3,3,[10, 10, 9, 6, 5, 5]),0x1097863d2b41097863d2b5215b4796038000000000000000000000000000000000),
   ((3,3,[10, 10, 10, 5, 5, 5]),0x2109786d4b32109786d5b32109786d5b4000000000000000000000000000000000)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 5000 in
theorem hpartTwo186 : CheckedTwo partTwo186 := by decide +kernel

def tableTwo := (((((partTwo0 ++ (partTwo3 ++ partTwo6)) ++ ((partTwo9 ++ partTwo12) ++ (partTwo15 ++ partTwo18))) ++ (((partTwo21 ++ partTwo24) ++ (partTwo27 ++ partTwo30)) ++ ((partTwo33 ++ partTwo36) ++ (partTwo39 ++ partTwo42)))) ++ ((((partTwo45 ++ partTwo48) ++ (partTwo51 ++ partTwo54)) ++ ((partTwo57 ++ partTwo60) ++ (partTwo63 ++ partTwo66))) ++ (((partTwo69 ++ partTwo72) ++ (partTwo75 ++ partTwo78)) ++ ((partTwo81 ++ partTwo84) ++ (partTwo87 ++ partTwo90))))) ++ (((((partTwo93 ++ partTwo96) ++ (partTwo99 ++ partTwo102)) ++ ((partTwo105 ++ partTwo108) ++ (partTwo111 ++ partTwo114))) ++ (((partTwo117 ++ partTwo120) ++ (partTwo123 ++ partTwo126)) ++ ((partTwo129 ++ partTwo132) ++ (partTwo135 ++ partTwo138)))) ++ ((((partTwo141 ++ partTwo144) ++ (partTwo147 ++ partTwo150)) ++ ((partTwo153 ++ partTwo156) ++ (partTwo159 ++ partTwo162))) ++ (((partTwo165 ++ partTwo168) ++ (partTwo171 ++ partTwo174)) ++ ((partTwo177 ++ partTwo180) ++ (partTwo183 ++ partTwo186))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sameTwo : tableTwo.map Prod.fst = double := by decide +kernel

theorem allTwo : CheckedTwo tableTwo := (bothTwo (bothTwo (bothTwo (bothTwo (bothTwo hpartTwo0 (bothTwo hpartTwo3 hpartTwo6)) (bothTwo (bothTwo hpartTwo9 hpartTwo12) (bothTwo hpartTwo15 hpartTwo18))) (bothTwo (bothTwo (bothTwo hpartTwo21 hpartTwo24) (bothTwo hpartTwo27 hpartTwo30)) (bothTwo (bothTwo hpartTwo33 hpartTwo36) (bothTwo hpartTwo39 hpartTwo42)))) (bothTwo (bothTwo (bothTwo (bothTwo hpartTwo45 hpartTwo48) (bothTwo hpartTwo51 hpartTwo54)) (bothTwo (bothTwo hpartTwo57 hpartTwo60) (bothTwo hpartTwo63 hpartTwo66))) (bothTwo (bothTwo (bothTwo hpartTwo69 hpartTwo72) (bothTwo hpartTwo75 hpartTwo78)) (bothTwo (bothTwo hpartTwo81 hpartTwo84) (bothTwo hpartTwo87 hpartTwo90))))) (bothTwo (bothTwo (bothTwo (bothTwo (bothTwo hpartTwo93 hpartTwo96) (bothTwo hpartTwo99 hpartTwo102)) (bothTwo (bothTwo hpartTwo105 hpartTwo108) (bothTwo hpartTwo111 hpartTwo114))) (bothTwo (bothTwo (bothTwo hpartTwo117 hpartTwo120) (bothTwo hpartTwo123 hpartTwo126)) (bothTwo (bothTwo hpartTwo129 hpartTwo132) (bothTwo hpartTwo135 hpartTwo138)))) (bothTwo (bothTwo (bothTwo (bothTwo hpartTwo141 hpartTwo144) (bothTwo hpartTwo147 hpartTwo150)) (bothTwo (bothTwo hpartTwo153 hpartTwo156) (bothTwo hpartTwo159 hpartTwo162))) (bothTwo (bothTwo (bothTwo hpartTwo165 hpartTwo168) (bothTwo hpartTwo171 hpartTwo174)) (bothTwo (bothTwo hpartTwo177 hpartTwo180) (bothTwo hpartTwo183 hpartTwo186))))))

theorem coveredTwo {r : Profile} (hr : r ∈ double) : ∃ n, CheckTwo r n := by
  rw [← sameTwo] at hr
  obtain ⟨⟨r',n⟩,hn,h⟩ := List.mem_map.mp hr
  subst r
  exact ⟨n,allTwo _ hn⟩

end MarkedPair

namespace FourRows

variable {V : Type} [DecidableEq V]

variable {X Y R T U S : Finset V}

def tag (X Y R T : Finset V) (i : V) : ℕ :=
  (if i ∈ X then 8 else 0) + (if i ∈ Y then 4 else 0) +
  (if i ∈ R then 2 else 0) + (if i ∈ T then 1 else 0)

theorem tags (X Y R T : Finset V) (i : V) :
    ((tag X Y R T i).testBit 3 = true ↔ i ∈ X) ∧
    ((tag X Y R T i).testBit 2 = true ↔ i ∈ Y) ∧
    ((tag X Y R T i).testBit 1 = true ↔ i ∈ R) ∧
    ((tag X Y R T i).testBit 0 = true ↔ i ∈ T) := by
  by_cases h₁ : i ∈ X <;> by_cases h₂ : i ∈ Y <;>
    by_cases h₃ : i ∈ R <;> by_cases h₄ : i ∈ T <;>
    simp only [tag,h₁,h₂,h₃,h₄,if_true,if_false] <;> decide

theorem modify {k t : ℕ} {i : V} (hi : i ∈ U) (hb : k.testBit t = true ↔ i ∈ X) :
    bit k t ≤ (U ∩ X).card ∧ (U.erase i ∩ X).card = (U ∩ X).card - bit k t := by
  rw [erase_inter,card_erase_eq_ite]
  by_cases hx : i ∈ X
  · have h := hb.mpr hx
    have hmem := mem_inter.mpr ⟨hi,hx⟩
    simpa [bit,h,hmem] using (card_pos.mpr (show (U ∩ X).Nonempty from ⟨i,hmem⟩))
  · have h : k.testBit t = false := Bool.eq_false_iff.mpr (mt hb.mp hx)
    simp [bit,h,hx]

set_option maxHeartbeats 1000000 in
theorem arrange (hxy : Disjoint X Y) (hrt : Disjoint R T) (U : Finset V) (cap : ℕ)
    (hc : ∀ i ∈ U, tag X Y R T i ≤ cap) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = U ∧
      l.map (tag X Y R T) ∈ layouts U.card cap (U ∩ X).card (U ∩ Y).card
        (U ∩ R).card (U ∩ T).card := by
  induction U using Finset.strongInductionOn generalizing cap with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · exact ⟨[],by simp [layouts]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image U (tag X Y R T) hu
    let k := tag X Y R T i
    obtain ⟨l,hn,hs,hL⟩ := ih (U.erase i) (erase_ssubset hi) k
      (fun j hj => hmax j (mem_erase.mp hj).2)
    have hnot : i ∉ l := by
      intro h
      have hm := List.mem_toFinset.mpr h
      rw [hs] at hm
      exact (mem_erase.mp hm).1 rfl
    refine ⟨i::l,List.nodup_cons.mpr ⟨hnot,hn⟩,by simp [hs,insert_erase hi],?_⟩
    obtain ⟨hX,hY,hR,hT⟩ := tags X Y R T i
    obtain ⟨bX,eX⟩ := modify hi hX
    obtain ⟨bY,eY⟩ := modify hi hY
    obtain ⟨bR,eR⟩ := modify hi hR
    obtain ⟨bT,eT⟩ := modify hi hT
    have ha : (U ∩ X).card + (U ∩ Y).card ≤ U.card := by
      have hd : Disjoint (U ∩ X) (U ∩ Y) := hxy.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    have hb : (U ∩ R).card + (U ∩ T).card ≤ U.card := by
      have hd : Disjoint (U ∩ R) (U ∩ T) := hrt.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    have hd : bit k 1 + bit k 0 ≤ 1 := by
      have hr : k.testBit 1 = true ↔ i ∈ R := hR
      have ht : k.testBit 0 = true ↔ i ∈ T := hT
      by_cases hi : i ∈ R
      · have ht' := Bool.eq_false_iff.mpr (mt ht.mp (disjoint_left.mp hrt hi))
        simp [bit,hr.mpr hi,ht']
      · have h := Bool.eq_false_iff.mpr (mt hr.mp hi)
        cases e : k.testBit 0 <;> simp [bit,h,e]
    have he := card_erase_add_one hi
    rw [← he,layouts,if_neg (by omega),List.map_cons]
    refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le (hc i hi)),?_⟩
    rw [if_pos ⟨bX,bY,bR,bT,hd⟩]
    rw [eX,eY,eR,eT] at hL
    exact List.mem_map.mpr ⟨_,hL,rfl⟩


theorem ordered {n : ℕ} (hxy : Disjoint X Y) (hrt : Disjoint R T) (hU : U.card = n) :
    ∃ l ∈ layouts n 10 (U ∩ X).card (U ∩ Y).card (U ∩ R).card (U ∩ T).card,
      ∃ g : Fin n ↪ V, univ.map g = U ∧
        (∀ i : Fin n, (l[i.val]?.getD 0) = tag X Y R T (g i)) := by
  have hb (i : V) (_ : i ∈ U) : tag X Y R T i ≤ 10 := by
    have a : (if i ∈ X then 8 else 0) + (if i ∈ Y then 4 else 0) ≤ 8 := by
      by_cases h : i ∈ X
      · simp [h,disjoint_left.mp hxy h]
      · simp [h]; split_ifs <;> decide
    have b : (if i ∈ R then 2 else 0) + (if i ∈ T then 1 else 0) ≤ 2 := by
      by_cases h : i ∈ R
      · simp [h,disjoint_left.mp hrt h]
      · simp [h]; split_ifs <;> decide
    unfold tag
    omega
  obtain ⟨l,hn,hs,hL⟩ := arrange hxy hrt U 10 hb
  rw [hU] at hL
  have hl : l.length = n := by rw [← List.toFinset_card_of_nodup hn,hs,hU]
  let g : Fin n ↪ V := ⟨fun i => l.get (i.cast hl.symm),
    (List.nodup_iff_injective_get.mp hn).comp (Fin.cast_injective _)⟩
  refine ⟨l.map (tag X Y R T),hL,g,?_,?_⟩
  · refine eq_of_subset_of_card_le ?_ (by simp [hU])
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [← hs]
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  · intro i
    have h : i.val < l.length := by omega
    rw [List.getElem?_map,List.getElem?_eq_getElem h]
    rfl

end FourRows
namespace FourRows

variable {m n d mask : ℕ} {V : Type} {C : SimpleGraph V} {S : Finset V}

theorem realize {D : SimpleGraph (Fin d)} {h : 0 < n} {allow code}
    (hvalid : Valid h d mask allow code) (f : Fin n ↪ V)
    (hallow : ∀ i j : Fin n, i < j → C.Adj (f i) (f j) → allow i.val j.val = true)
    (hD : ∀ i j : Fin d, i < j → D.Adj i j → mask.testBit (i.val*d+j.val) = false) :
    D ⊑ Cᶜ := by
  let loc (i : Fin d) := index h code i.val
  have hi : Function.Injective loc := by
    intro i j e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact (hvalid i j hij).1 e
    · exact (hvalid j i hji).1 e.symm
  have avoid (i j : Fin d) (hij : i < j) (hadj : D.Adj i j) :
      ¬ C.Adj (f (loc i)) (f (loc j)) := by
    intro hC
    have hfalse := (hvalid i j hij).2 (hD i j hij hadj)
    rcases lt_or_gt_of_ne (hvalid i j hij).1 with hp|hp
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_left hv,max_eq_right hv,hallow _ _ hp hC] at hfalse
      contradiction
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_right hv,max_eq_left hv,hallow _ _ hp hC.symm] at hfalse
      contradiction
  refine ⟨⟨⟨f ∘ loc,?_⟩,f.injective.comp hi⟩⟩
  intro i j hij
  apply (compl_adj C _ _).mpr
  refine ⟨fun h => hij.ne (hi (f.injective h)),?_⟩
  rcases lt_or_gt_of_ne hij.ne with h|h
  · exact avoid i j h hij
  · exact fun he => avoid j i h hij.symm he.symm

-- The concatenation uses the Fin.addCases construction from packed_app_left,
-- due to @kumagi in https://github.com/lefttosolve2/open-math-agents/pull/366712.
theorem assemble (g : Fin n ↪ V) (h : Fin m ↪ V)
    (hg : univ.map g = S) (hh : ∀ i, h i ∉ S) :
    ∃ f : Fin (n+m) ↪ V, (∀ i, f (Fin.castAdd m i) = g i) ∧
      (∀ j, f (Fin.natAdd n j) = h j) := by
  have ne (i : Fin n) (j : Fin m) : g i ≠ h j := by
    intro e
    apply hh j
    rw [← hg]
    exact mem_map.mpr ⟨i,mem_univ _,e⟩
  let f : Fin (n+m) → V := fun i => Fin.addCases (m:=n) (n:=m) (motive:=fun _ => V) g h i
  have hl (i : Fin n) : f (i.castAdd m) = g i := Fin.addCases_left _
  have hr (i : Fin m) : f (Fin.natAdd n i) = h i := Fin.addCases_right _
  refine ⟨⟨f,?_⟩,hl,hr⟩
  intro i j e
  cases i using Fin.addCases (m:=n) (n:=m) <;> cases j using Fin.addCases (m:=n) (n:=m)
  · rw [hl,hl] at e
    exact congrArg (Fin.castAdd m) (g.injective e)
  · rw [hl,hr] at e
    exact (ne _ _ e).elim
  · rw [hr,hl] at e
    exact (ne _ _ e.symm).elim
  · rw [hr,hr] at e
    exact congrArg (Fin.natAdd n) (h.injective e)

end FourRows
namespace SparseNumbering

variable {V : Type} [DecidableEq V] {U : Finset V} {C : SimpleGraph V}

def Numbered (U : Finset V) (p : V → ℕ) : Prop :=
  Set.InjOn p U ∧ ∀ i ∈ U, p i < U.card

def Sparse (C : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z

theorem numbered (U : Finset V) : ∃ p, Numbered U p := by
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

set_option maxHeartbeats 1200000 in
theorem paired (h : Sparse C U) : ∃ p, Numbered U p ∧
    ∀ i ∈ U, ∀ j ∈ U, C.Adj i j → p i / 2 = p j / 2 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : ∃ i ∈ U, ∃ j ∈ U, C.Adj i j
    · obtain ⟨x,hx,y,hy,e⟩ := he
      let W := (U.erase x).erase y
      have hw : W ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
      have mem {i} (hi : i ∈ U) (a : i ≠ x) (b : i ≠ y) : i ∈ W :=
        mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hi⟩⟩
      have hlt : W ⊂ U := ⟨hw,fun f => (mem_erase.mp (f hy)).1 rfl⟩
      have hsize : U.card = W.card + 2 := by
        have h₁ := card_erase_add_one hx
        have h₂ := card_erase_add_one (mem_erase.mpr ⟨e.ne.symm,hy⟩ : y ∈ U.erase x)
        unfold W
        omega
      obtain ⟨p,hp,hed⟩ := ih W hlt
        (fun i hi j hj k hk => h i (hw hi) j (hw hj) k (hw hk))
      let q (i : V) := if i = x then 0 else if i = y then 1 else p i + 2
      have qx : q x = 0 := by simp [q]
      have qy : q y = 1 := by simp [q,e.ne.symm]
      have eq (i : V) (a : i ≠ x) (b : i ≠ y) : q i = p i + 2 := by simp [q,a,b]
      refine ⟨q,⟨?_,?_⟩,?_⟩
      · intro i hi j hj hq
        change i ∈ U at hi
        change j ∈ U at hj
        by_cases a : i = x
        · subst i
          simp only [qx] at hq
          by_contra hn
          simp only [q,if_neg (Ne.symm hn)] at hq
          split at hq <;> omega
        by_cases b : i = y
        · subst i
          simp only [qy] at hq
          by_contra hn
          simp only [q,if_neg (Ne.symm hn)] at hq
          split at hq <;> omega
        rw [eq i a b] at hq
        by_cases c : j = x
        · rw [c,qx] at hq; omega
        by_cases d : j = y
        · rw [d,qy] at hq; omega
        rw [eq j c d] at hq
        exact hp.1 (mem hi a b) (mem hj c d) (by omega)
      · intro i hi
        by_cases a : i = x
        · rw [a,qx]; omega
        by_cases b : i = y
        · rw [b,qy]; omega
        rw [eq i a b]
        have := hp.2 i (mem hi a b)
        omega
      · intro i hi j hj ij
        by_cases a : i = x
        · subst i
          rw [h x hx j hj y hy ij e,qx,qy]
        by_cases b : i = y
        · subst i
          rw [h y hy j hj x hx ij e.symm,qy,qx]
        have c : j ≠ x := by
          intro he; subst j
          exact b (h x hx i hi y hy ij.symm e)
        have d : j ≠ y := by
          intro he; subst j
          exact a (h y hy i hi x hx ij.symm e.symm)
        rw [eq i a b,eq j c d]
        have := hed i (mem hi a b) j (mem hj c d) ij
        omega
    obtain ⟨p,hp⟩ := numbered U
    exact ⟨p,hp,fun i hi j hj ij => (he ⟨i,hi,j,hj,ij⟩).elim⟩

theorem label {n : ℕ} (h : Sparse C U) (hs : U.card = n) :
    ∃ f : Fin n ↪ V, ∀ i j, C.Adj (f i) (f j) → i.val / 2 = j.val / 2 := by
  obtain ⟨p,hp,e⟩ := paired h
  have him : U.image p = range n := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((hp.2 u hu).trans_eq hs)
    · rw [card_range,card_image_iff.mpr hp.1,hs]
  have pick (i : Fin n) : ∃ v ∈ U, p v = i.val := by
    apply mem_image.mp
    rw [him]
    exact mem_range.mpr i.isLt
  choose f hf hg using pick
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    rw [← hg i,← hg j,h]
  refine ⟨⟨f,hinj⟩,?_⟩
  intro i j hij
  have := e _ (hf i) _ (hf j) hij
  rwa [hg,hg] at this

end SparseNumbering
namespace SharedNeighbors

variable {V : Type} [DecidableEq V] {C : SimpleGraph V} {S : Finset V} {r s a b u : V}

noncomputable def A (C : SimpleGraph V) (S : Finset V) (x : V) := S.filter (C.Adj x)

theorem sep (ht : C.CliqueFree 3) (h : C.Adj r s) :
    Disjoint (A C S r) (A C S s) := by
  exact disjoint_left.mpr (fun _ p q => ht _ (is3Clique_triple_iff.mpr
    ⟨h,(mem_filter.mp p).2,(mem_filter.mp q).2⟩))

def Meet (C : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ (S : Finset V), S.card = n → C.IsIndepSet (S : Set V) →
    ∀ r s, r ∉ S → s ∉ S → r ≠ s → (A C S r).card ≤ 2 → (A C S s).card ≤ 2 →
      ¬ Disjoint (A C S r) (A C S s)

theorem full {n} (ht : C.CliqueFree 3) (hm : Meet C n) (hc : S.card = n)
    (hi : C.IsIndepSet (S : Set V)) (hr : r ∉ S) (hs : s ∉ S) (hne : r ≠ s)
    (hR : (A C S r).card ≤ 2) (hT : (A C S s).card ≤ 2) :
    (A C S r).card = 2 := by
  have hd := hm S hc hi r s hr hs hne hR hT
  obtain ⟨u,hu,_⟩ := not_disjoint_iff.mp hd
  have huS := (mem_filter.mp hu).1
  have hn : ¬ C.Adj r s := fun e => hd (sep ht e)
  by_contra h
  have hun := card_le_one.mp (show (A C S r).card ≤ 1 by omega)
  let T := insert r (S.erase u)
  have hrt : r ∉ S.erase u := fun h => hr (mem_erase.mp h).2
  have hc' : T.card = n := by
    unfold T
    rw [card_insert_of_notMem hrt,card_erase_add_one huS,hc]
  have avoid (i : V) (h : i ∈ S.erase u) : ¬ C.Adj r i := by
    obtain ⟨hi,hu'⟩ := mem_erase.mp h
    exact fun e => hi (hun i (mem_filter.mpr ⟨hu',e⟩) u hu)
  have hI : C.IsIndepSet (T : Set V) := by
    intro i h₁ j h₂ ne e
    rcases mem_insert.mp h₁ with rfl|ha <;> rcases mem_insert.mp h₂ with rfl|hb
    · exact ne rfl
    · exact avoid j hb e
    · exact avoid i ha e.symm
    · exact hi (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne e
  have hur : u ≠ r := fun e => hr (e ▸ huS)
  have h₁ : u ∉ T := by simp [T,hur]
  have h₂ : s ∉ T := by simp [T,hne.symm,hs]
  have h₃ : u ≠ s := fun e => hs (e ▸ huS)
  have h₄ : A C T u ⊆ {r} := by
    intro i hj
    obtain ⟨hi',e⟩ := mem_filter.mp hj
    rcases mem_insert.mp hi' with k|k
    · exact mem_singleton.mpr k
    · exact (hi huS (mem_erase.mp k).2 e.ne e).elim
  have h₅ : A C T s ⊆ A C S s := by
    intro i hj
    obtain ⟨hi',e⟩ := mem_filter.mp hj
    rcases mem_insert.mp hi' with rfl|k
    · exact (hn e.symm).elim
    · exact mem_filter.mpr ⟨(mem_erase.mp k).2,e⟩
  apply hm T hc' hI u s h₁ h₂ h₃ ((card_le_card h₄).trans (by simp)) ((card_le_card h₅).trans hT)
  refine disjoint_left.mpr ?_
  intro i qi ri
  have e := (mem_filter.mp ri).2
  rw [mem_singleton.mp (h₄ qi)] at e
  exact hn e.symm

theorem other {X : Finset V} (hc : X.card = 2) (hu : u ∈ X) :
    ∃ a, a ≠ u ∧ X = {a,u} := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp hc
  rw [h] at hu
  rcases mem_insert.mp hu with rfl|e
  · exact ⟨b,hab.symm,by rw [h,pair_comm]⟩
  · rw [mem_singleton.mp e]
    exact ⟨a,hab,h⟩

theorem marked {n} (ht : C.CliqueFree 3) (hm : Meet C n) (hc : S.card = n)
    (hi : C.IsIndepSet (S : Set V)) (hr : r ∉ S) (hs : s ∉ S) (hne : r ≠ s)
    (hR : (A C S r).card ≤ 2) (hT : (A C S s).card ≤ 2) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ C.Adj r s ∧
      (A C S r = {a,b} ∧ A C S s = {a,b} ∨
        ∃ z ∈ S, z ≠ a ∧ z ≠ b ∧ A C S r = {a,z} ∧ A C S s = {b,z}) := by
  have hd := hm S hc hi r s hr hs hne hR hT
  have hn : ¬ C.Adj r s := fun e => hd (sep ht e)
  obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp hd
  obtain ⟨a,ha,h₁⟩ := other (full ht hm hc hi hr hs hne hR hT) hu
  obtain ⟨b,hb,h₂⟩ := other (full ht hm hc hi hs hr hne.symm hT hR) hv
  have h₃ : a ∈ S := (mem_filter.mp (show a ∈ A C S r by simp [h₁])).1
  have h₄ : b ∈ S := (mem_filter.mp (show b ∈ A C S s by simp [h₂])).1
  have h₅ := (mem_filter.mp hu).1
  by_cases h : a = b
  · subst b
    exact ⟨a,h₃,u,h₅,ha,hn,.inl ⟨h₁,h₂⟩⟩
  · exact ⟨a,h₃,b,h₄,h,hn,.inr ⟨u,h₅,ha.symm,hb.symm,h₁,h₂⟩⟩

end SharedNeighbors
namespace MarkedPair

open FourRows SharedNeighbors
abbrev V := Fin 21
abbrev Graph := SimpleGraph V

structure Frame (C : Graph) where
  S : Finset V
  F : Finset V
  U : Finset V
  Z : Finset V
  r : V
  s : V
  a : V
  b : V
  ht : C.CliqueFree 3
  hi : C.IsIndepSet (S : Set V)
  hs : S = insert a (insert b F)
  ab : a ≠ b
  na : a ∉ F
  nb : b ∉ F
  zr : Z = ∅ ∨ ∃ t ∈ F, Z = {t}
  nr : r ∉ S
  ns : s ∉ S
  rs : r ≠ s
  er : ∀ i ∈ S, C.Adj i r ↔ i = a ∨ i ∈ Z ∨ (i = b ∧ Z = ∅)
  es : ∀ i ∈ S, C.Adj i s ↔ i = b ∨ i ∈ Z ∨ (i = a ∧ Z = ∅)
  cf : F.card = 6
  cu : U.card = 11
  out : ∀ x ∈ U, x ∉ S ∧ x ≠ r ∧ x ≠ s
  high : ∀ x ∈ U, 3 ≤ (A C S x).card

variable {C : Graph} {x y u v : V} {z : Fin 7} {l : Layout}

theorem makeFrame (ht : C.CliqueFree 3) (S : Finset V) (hc : S.card = 8)
    (hi : C.IsIndepSet (S : Set V)) (hm : Meet C 8)
    (hc' : ((univ \ S).filter (fun x => (A C S x).card ≤ 2)).card = 2) :
    Nonempty (Frame C) := by
  let L := (univ \ S).filter (fun x => (A C S x).card ≤ 2)
  obtain ⟨r,s,hrs,e⟩ := card_eq_two.mp hc'
  change L = {r,s} at e
  have hr : r ∈ L := by simp [e]
  have h' : s ∈ L := by simp [e]
  have nr := (mem_sdiff.mp (mem_filter.mp hr).1).2
  have ns := (mem_sdiff.mp (mem_filter.mp h').1).2
  obtain ⟨a,ha,b,hb,hab,_,hz⟩ := SharedNeighbors.marked ht hm hc hi nr ns hrs (mem_filter.mp hr).2
    (mem_filter.mp h').2
  let F := (S.erase a).erase b
  let U := (univ \ S) \ L
  have hu : U.card = 11 := by
    unfold U
    rw [card_sdiff_of_subset (filter_subset _ _),card_sdiff_of_subset (subset_univ _),hc,hc']
    decide
  have hf : F.card = 6 := by
    unfold F
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),card_erase_of_mem ha,hc]
  have hs : S = insert a (insert b F) := by
    unfold F
    rw [insert_erase (mem_erase.mpr ⟨hab.symm,hb⟩),insert_erase ha]
  have na : a ∉ F := by simp [F]
  have nb : b ∉ F := by simp [F]
  have hZ : ∃ Z : Finset V, (Z = ∅ ∨ ∃ t ∈ F, Z = {t}) ∧
      (∀ i ∈ S, C.Adj i r ↔ i = a ∨ i ∈ Z ∨ (i = b ∧ Z = ∅)) ∧
      (∀ i ∈ S, C.Adj i s ↔ i = b ∨ i ∈ Z ∨ (i = a ∧ Z = ∅)) := by
    have adj (x i : V) (hi : i ∈ S) : C.Adj i x ↔ i ∈ A C S x := by
      rw [A,mem_filter,and_iff_right hi,adj_comm]
    rcases hz with ⟨h₁,h₂⟩|⟨t,ht,h₁,h₂,ha,hb⟩
    · refine ⟨∅,.inl rfl,?_,?_⟩
      · intro i hi; simp [adj r i hi,h₁]
      · intro i hi; simp [adj s i hi,h₂,or_comm]
    · have tf : t ∈ F := mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,ht⟩⟩
      refine ⟨{t},.inr ⟨t,tf,rfl⟩,?_,?_⟩
      · intro i hi; simp [adj r i hi,ha]
      · intro i hi; simp [adj s i hi,hb]
  obtain ⟨Z,hz,er,es⟩ := hZ
  refine ⟨⟨S,F,U,Z,r,s,a,b,ht,hi,hs,hab,na,nb,hz,nr,ns,hrs,er,es,hf,hu,?_,?_⟩⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    simp only [e,mem_insert,mem_singleton,not_or] at h₂
    exact ⟨(mem_sdiff.mp h₁).2,h₂⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))

variable (J : Frame C)

noncomputable def cut (J : Frame C) (x : V) := J.F ∩ A C J.S x

theorem inS {t} (ht : t ∈ J.F) : t ∈ J.S := by rw [J.hs]; exact mem_insert_of_mem (mem_insert_of_mem ht)

theorem ca : J.a ∈ J.S := by rw [J.hs]; simp
theorem cb : J.b ∈ J.S := by rw [J.hs]; simp

theorem cut_iff {t : V} (ht : t ∈ J.F) (x : V) :
    t ∈ cut J x ↔ C.Adj t x := by
  simp only [cut,A,mem_inter,mem_filter,ht,inS J ht,true_and,adj_comm C x t]

theorem count (x : V) : (A C J.S x).card = (cut J x).card +
    (if C.Adj J.a x then 1 else 0) + (if C.Adj J.b x then 1 else 0) := by
  have eq : cut J x = J.F.filter (C.Adj x) := by
    ext t
    by_cases h : t ∈ J.F
    · simp [cut,A,h,inS J h]
    · simp [cut,h]
  rw [eq,A,J.hs]
  have ha : J.a ∉ insert J.b J.F := by simp [J.ab,J.na]
  have aux (U : Finset V) (t : V) (h : t ∉ U) :
      ((insert t U).filter (C.Adj x)).card =
        (U.filter (C.Adj x)).card + (if C.Adj t x then 1 else 0) := by
    by_cases e : C.Adj x t
    · simp [e,filter_insert,e.symm,card_insert_of_notMem,h]
    · have f : ¬ C.Adj t x := fun h => e h.symm
      simp [filter_insert,e,f]
  rw [aux _ _ ha,aux _ _ J.nb]
  omega

end MarkedPair
namespace MarkedPair

open FourRows SharedNeighbors

variable {C : Graph} {J : Frame C} {x y u v : V} {z : Fin 7} {l : Layout}
  {g : Fin 8 ↪ V} {D : SimpleGraph (Fin 11)}

structure Head (J : Frame C) (g : Fin 8 ↪ V) (z : Fin 7) : Prop where
  tabs : univ.map g = J.S
  ga : g 6 = J.a
  gb : g 7 = J.b
  frame : ∀ i : Fin 6, g (i.castAdd 2) ∈ J.F
  hit : ∀ i : Fin 6, g (i.castAdd 2) ∈ J.Z ↔ i.val = z.val
  none : J.Z = ∅ ↔ z.val = 6

theorem makeHead (J : Frame C) (d : Fin 6 ↪ V) (hd : univ.map d = J.F) :
    ∃ g z, Head J g z ∧ ∀ i : Fin 6, g (i.castAdd 2) = d i := by
  let h : Fin 2 → V := ![J.a,J.b]
  have e : Function.Injective h := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [h,J.ab,J.ab.symm] at he ⊢
  have hn (i : Fin 2) : h i ∉ J.F := by fin_cases i; exact J.na; exact J.nb
  obtain ⟨g,gd,gh⟩ := assemble d ⟨h,e⟩ hd hn
  have ga : g 6 = J.a := gh 0
  have gb : g 7 = J.b := gh 1
  have hf (i : Fin 6) : g (i.castAdd 2) ∈ J.F := by
    rw [gd,← hd]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hs : univ.map g = J.S := by
    have hc : J.S.card = 8 := by
      rw [J.hs,card_insert_of_notMem (by simp [J.ab,J.na]),card_insert_of_notMem J.nb,J.cf]
    refine eq_of_subset_of_card_le ?_ (by simp [hc])
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    rcases (show i.val < 6 ∨ i = 6 ∨ i = 7 by fin_cases i <;> decide) with hi|rfl|rfl
    · exact inS J (hf ⟨i.val,hi⟩)
    · rw [ga];exact ca J
    · rw [gb];exact cb J
  rcases J.zr with hz|⟨t,ht,hz⟩
  · refine ⟨g,6,⟨hs,ga,gb,hf,?_,iff_of_true hz rfl⟩,gd⟩
    intro i
    rw [hz]
    change g (i.castAdd 2) ∈ (∅ : Finset V) ↔ i.val = 6
    simp;omega
  · rw [← hd] at ht
    obtain ⟨i,_,rfl⟩ := mem_map.mp ht
    refine ⟨g,i.castAdd 1,⟨hs,ga,gb,hf,?_,?_⟩,gd⟩
    · intro j
      rw [gd,hz,mem_singleton,d.injective.eq_iff,Fin.ext_iff]
      rfl
    · simp [hz];omega

theorem Head.inside (h : Head J g z) (i : Fin 8) : g i ∈ J.S := by
  rw [← h.tabs]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem Head.low (h : Head J g z) (i : Fin 8) :
    (marked z.val i.val 8 = true ↔ C.Adj (g i) J.r) ∧
    (marked z.val i.val 9 = true ↔ C.Adj (g i) J.s) := by
  have hz : g i ∈ J.Z ↔ i.val < 6 ∧ i.val = z.val := by
    by_cases hi : i.val < 6
    · rw [and_iff_right hi];exact h.hit ⟨i.val,hi⟩
    have hn : g i ∉ J.Z := by
      rcases J.zr with he|⟨t,ht,he⟩
      · simp [he]
      intro hm
      rw [he,mem_singleton] at hm
      rw [← hm] at ht
      rcases (show i = 6 ∨ i = 7 by omega) with rfl|rfl
      · rw [h.ga] at ht; exact J.na ht
      · rw [h.gb] at ht; exact J.nb ht
    simp [hn,hi]
  rw [J.er _ (h.inside i),J.es _ (h.inside i),hz,h.none,← h.ga,← h.gb]
  simp only [g.injective.eq_iff,Fin.ext_iff,marked,if_true,if_neg (by decide : ¬ (9:ℕ) = 8),decide_eq_true_eq]
  change ((i.val = 6 ∨ i.val = z.val ∨ (i.val = 7 ∧ z.val = 6)) ↔ (i.val = 6 ∨ (i.val < 6 ∧ i.val = z.val) ∨ (i.val = 7 ∧ z.val = 6))) ∧ ((i.val = 7 ∨ i.val = z.val) ↔ (i.val = 7 ∨ (i.val < 6 ∧ i.val = z.val) ∨ (i.val = 6 ∧ z.val = 6)))
  constructor <;> omega

theorem Head.pull (h : Head J g z) {t : V} (ht : t ∈ J.F) :
    ∃ i : Fin 6, g (i.castAdd 2) = t := by
  have hm := inS J ht
  rw [← h.tabs] at hm
  obtain ⟨i,_,rfl⟩ := mem_map.mp hm
  have ha : i ≠ 6 := by intro e;rw [e,h.ga] at ht;exact J.na ht
  have hb : i ≠ 7 := by intro e;rw [e,h.gb] at ht;exact J.nb ht
  exact ⟨⟨i.val,by omega⟩,rfl⟩

abbrev Target (D : SimpleGraph (Fin 11)) : Prop :=
  ∀ i j : Fin 11, i < j → D.Adj i j → mask.testBit (i.val*11+j.val) = false

set_option maxHeartbeats 1000000 in
theorem lift {n p q w : ℕ} {hn : 0 < 8+n} (h : Head J g z) (hD : Target D)
    (hw : Valid hn 11 mask (edge l z.val p q) w)
    (k : Fin n ↪ V) (hk : ∀ i, k i ∉ J.S)
    (he : ∀ i : Fin 8, ∀ j : Fin n,
      touch l z.val p q i.val (8+j.val) = true ↔ C.Adj (g i) (k j))
    (hnone : p ≠ 3 → ∀ i j : Fin n, i.val = 0 → j.val = 3 → ¬ C.Adj (k i) (k j)) :
    D ⊑ Cᶜ := by
  obtain ⟨f,hg,hf⟩ := assemble g k h.tabs hk
  refine realize hw f ?_ hD
  intro i j hij e
  have low (i : Fin (8+n)) (hi : i.val < 8) : f i = g ⟨i.val,hi⟩ := hg ⟨i.val,hi⟩
  have high (i : Fin (8+n)) (hi : ¬ i.val < 8) :
      f i = k ⟨i.val-8,by omega⟩ := by
    rw [← hf]
    congr 1
    ext; simp; omega
  rw [edge]
  by_cases hj : j.val < 8
  · have hi : i.val < 8 := by omega
    rw [low i hi,low j hj] at e
    exact (J.hi (h.inside _) (h.inside _) e.ne e).elim
  rw [if_neg hj]
  rw [high j hj] at e
  let b : Fin n := ⟨j.val-8,by omega⟩
  have eb : 8+b.val = j.val := by change 8+(j.val-8)=j.val; omega
  by_cases hi : i.val < 8
  · rw [if_pos hi,← eb]
    rw [low i hi] at e
    exact (he _ b).mpr e
  let a : Fin n := ⟨i.val-8,by omega⟩
  have ea : 8+a.val = i.val := by change 8+(i.val-8)=i.val; omega
  rw [high i hi] at e
  have hbad : ¬ (p ≠ 3 ∧ i.val = 8 ∧ j.val = 11) :=
    fun m => hnone m.1 a b (by omega) (by omega) e
  rw [if_neg hi,if_neg hbad,← ea,← eb,decide_eq_true_eq]
  intro t ha
  exact Bool.eq_false_iff.mpr (fun hb => J.ht _
    (is3Clique_triple_iff.mpr ⟨(he t a).mp ha,(he t b).mp hb,e⟩))

end MarkedPair
namespace MarkedPair

open FourRows SharedNeighbors

variable {C : Graph} {J : Frame C} {x y u v : V} {z : Fin 7} {l : Layout}
  {g : Fin 8 ↪ V} {D : SimpleGraph (Fin 11)}

def linked (J : Frame C) (x : V) := C.Adj J.a x ∧ C.Adj J.b x

def exactRow (_J : Frame C) (g : Fin 8 ↪ V) (l : Layout) (i : Nat) (x : V) :=
  ∀ j : Fin 6, (col l j.val).testBit i = true ↔ C.Adj (g (j.castAdd 2)) x

theorem exactRows {X Y R T : Finset V} (h : Head J g z)
    (hl : ∀ i : Fin 6, col l i.val = tag X Y R T (g (i.castAdd 2))) :
    (∀ x, X = A C J.S x → exactRow J g l 3 x) ∧
    (∀ x, Y = A C J.S x → exactRow J g l 2 x) ∧
    (∀ x, R = A C J.S x → exactRow J g l 1 x) ∧
    (∀ x, T = A C J.S x → exactRow J g l 0 x) := by
  have mem (x : V) (i : Fin 6) : g (i.castAdd 2) ∈ A C J.S x ↔ C.Adj (g (i.castAdd 2)) x := by
    rw [A,mem_filter,and_iff_right (h.inside _),adj_comm]
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx i
    rw [hl,(tags X Y R T _).1,hx,mem]
  · intro x hx i
    rw [hl,(tags X Y R T _).2.1,hx,mem]
  · intro x hx i
    rw [hl,(tags X Y R T _).2.2.1,hx,mem]
  · intro x hx i
    rw [hl,(tags X Y R T _).2.2.2,hx,mem]

theorem line {j p q : ℕ} (h : Head J g z) (hj : 10 ≤ j)
    (hr : exactRow J g l (13-j) x)
    (ha : (p = j-9 ∨ (p=3 ∧ j=10)) ↔ C.Adj J.a x)
    (hb : (q = j-9 ∨ (p=3 ∧ j=10)) ↔ C.Adj J.b x) (i : Fin 8) :
    touch l z.val p q i.val j = true ↔ C.Adj (g i) x := by
  rw [touch,if_neg (Nat.not_lt.mpr hj)]
  rcases (show i.val < 6 ∨ i = 6 ∨ i = 7 by omega) with hi|rfl|rfl
  · rw [if_pos hi]
    exact hr ⟨i.val,hi⟩
  · rw [h.ga]
    simpa using ha
  · rw [h.gb]
    simpa using hb

theorem symbol (ht : C.CliqueFree 3) (a : V) (e : C.Adj x y) :
    ∃ p : Fin 3, (p.val = 1 ↔ C.Adj a x) ∧ (p.val = 2 ↔ C.Adj a y) := by
  by_cases h : C.Adj a x
  · have h' : ¬ C.Adj a y := fun hy => ht _ (is3Clique_triple_iff.mpr ⟨h,hy,e⟩)
    exact ⟨1,iff_of_true rfl h,iff_of_false (by decide) h'⟩
  by_cases h' : C.Adj a y
  · exact ⟨2,iff_of_false (by decide) h,iff_of_true rfl h'⟩
  exact ⟨0,iff_of_false (by decide) h,iff_of_false (by decide) h'⟩

theorem cardBound (hx : x ∈ J.U) (h : ¬ linked J x) :
    3 ≤ (cut J x).card + (if C.Adj J.a x ∨ C.Adj J.b x then 1 else 0) := by
  have H := J.high x hx
  rw [count] at H
  unfold linked at h
  by_cases ha : C.Adj J.a x <;> by_cases hb : C.Adj J.b x <;> simp [ha,hb] at h H ⊢ <;> omega

abbrev CertOne := ∀ {r : Profile}, r ∈ single → ∃ n, CheckOne r n
abbrev CertTwo := ∀ {r : Profile}, r ∈ double → ∃ n, CheckTwo r n

theorem single_mem {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ha' : a ≤ 6) (hb' : b ≤ 6) (hl : l ∈ layouts 6 10 a b 0 0) :
    (a,b,l) ∈ single := by
  refine List.mem_flatMap.mpr ⟨a-2,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b-2,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
  exact List.mem_map.mpr ⟨l,hl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem force (cert : CertOne) (hD : Target D) (hx : x ∈ J.U) (hy : y ∈ J.U)
    (e : C.Adj x y) (hn : ¬ C.Adj J.r y) (nx : ¬ linked J x) (ny : ¬ linked J y) :
    D ⊑ Cᶜ := by
  obtain ⟨p,px,py⟩ := symbol J.ht J.a e
  obtain ⟨q,qx,qy⟩ := symbol J.ht J.b e
  have hp : Possible (cut J x).card (cut J y).card p.val q.val := by
    refine ⟨?_,?_,?_⟩
    · intro h
      rcases (show p.val = 0 ∨ p.val = 1 ∨ p.val = 2 by omega) with hp|hp|hp
      · exact hp
      · exact (nx ⟨px.mp hp,qx.mp (h.symm.trans hp)⟩).elim
      · exact (ny ⟨py.mp hp,qy.mp (h.symm.trans hp)⟩).elim
    · simp only [px,qx]; exact cardBound hx nx
    · simp only [py,qy]; exact cardBound hy ny
  have ha : 2 ≤ (cut J x).card := by
    have := hp.2.1; split at this <;> omega
  have hb : 2 ≤ (cut J y).card := by
    have := hp.2.2; split at this <;> omega
  have cnt (t : V) : (cut J t).card ≤ 6 := (card_le_card inter_subset_left).trans J.cf.le
  obtain ⟨l,hl,d,hd,hm⟩ := ordered (sep (S:=J.S) J.ht e)
    (disjoint_empty_right (∅ : Finset V)) J.cf
  simp only [inter_empty,card_empty] at hl
  obtain ⟨n,ok⟩ := cert (single_mem ha hb (cnt x) (cnt y) hl)
  obtain ⟨g,z,h,hg⟩ := makeHead J d hd
  have hh (i : Fin 6) : col l i.val = tag (A C J.S x) (A C J.S y) ∅ ∅ (g (i.castAdd 2)) := by
    rw [hg]; exact hm i
  obtain ⟨a,b,_⟩ := exactRows h hh
  have Hx := line (j:=10) (p:=p.val) (q:=q.val) h (by decide) (a x rfl)
    (by simp [px,show p.val ≠ 3 by omega]) (by simp [qx,show p.val ≠ 3 by omega])
  have Hy := line (j:=11) (p:=p.val) (q:=q.val) h (by decide) (b y rfl)
    (by simp [py]) (by simp [qy])
  let k : Fin 4 → V := ![J.r,J.s,x,y]
  obtain ⟨ux,xr,xs⟩ := J.out x hx
  obtain ⟨uy,yr,ys⟩ := J.out y hy
  have inj : Function.Injective k := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [k,J.rs,J.rs.symm,e.ne,e.ne.symm,xr,xs,yr,ys,
      xr.symm,xs.symm,yr.symm,ys.symm] at h ⊢
  refine lift h hD (ok p q hp z) ⟨k,inj⟩ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact J.nr
    · exact J.ns
    · exact ux
    · exact uy
  · intro i j
    fin_cases j
    · exact (h.low i).1
    · exact (h.low i).2
    · exact Hx i
    · exact Hy i
  · intro _ i j hi hj
    have ei : i = 0 := by omega
    have ej : j = 3 := by omega
    subst i;subst j
    exact hn

end MarkedPair
namespace MarkedPair

open FourRows SharedNeighbors

variable {C : Graph} {J : Frame C} {x y u v : V} {z : Fin 7} {l : Layout}
  {g : Fin 8 ↪ V} {D : SimpleGraph (Fin 11)}
structure Oriented (J : Frame C) (x y : V) : Prop where
  hx : x ∈ J.U
  hy : y ∈ J.U
  e : C.Adj x y
  a : C.Adj J.a x
  b : C.Adj J.b x

theorem tri (ht : C.CliqueFree 3) (e : C.Adj x y) (f : C.Adj x u) (g : C.Adj y u) : False :=
  ht _ (is3Clique_triple_iff.mpr ⟨e,f,g⟩)

theorem Oriented.na (h : Oriented J x y) : ¬ C.Adj J.a y := fun g => tri J.ht h.a g h.e

theorem Oriented.nb (h : Oriented J x y) : ¬ C.Adj J.b y := fun g => tri J.ht h.b g h.e

theorem link (J : Frame C) (cert : CertOne) (hD : Target D) (hno : ¬ D ⊑ Cᶜ)
    (hx : x ∈ J.U) (hy : y ∈ J.U) (e : C.Adj x y) :
    Oriented J x y ∨ Oriented J y x := by
  by_cases a : linked J x
  · exact .inl ⟨hx,hy,e,a.1,a.2⟩
  by_cases b : linked J y
  · exact .inr ⟨hy,hx,e.symm,b.1,b.2⟩
  by_cases t : C.Adj J.r y
  · exact (hno (force cert hD hy hx e.symm (fun f => tri J.ht f t e) b a)).elim
  exact (hno (force cert hD hx hy e t a b)).elim

theorem Oriented.bounds (h : Oriented J x y) :
    (1 ≤ (cut J x).card ∧ (cut J x).card ≤ 3) ∧
    (3 ≤ (cut J y).card ∧ (cut J y).card ≤ 5) := by
  have hx := J.high x h.hx
  have hy := J.high y h.hy
  rw [count,if_pos h.a,if_pos h.b] at hx
  rw [count,if_neg h.na,if_neg h.nb] at hy
  have hsep : Disjoint (cut J x) (cut J y) :=
    (sep J.ht h.e).mono inter_subset_right inter_subset_right
  have hc : (cut J x).card + (cut J y).card ≤ 6 := by
    rw [← card_union_of_disjoint hsep]
    exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans J.cf.le
  omega

theorem double_mem {a b c d : Nat} (ha : 1 ≤ a ∧ a ≤ 3) (hb : 3 ≤ b ∧ b ≤ 5)
    (hc : 1 ≤ c ∧ c ≤ 3) (hd : 3 ≤ d ∧ d ≤ 5) (hl : l ∈ layouts 6 10 a b c d) :
    (a,b,l) ∈ double := by
  refine List.mem_flatMap.mpr ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b-3,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨c-1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨d-3,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,
      Nat.sub_add_cancel hc.1,Nat.sub_add_cancel hd.1]
  exact List.mem_map.mpr ⟨l,hl,rfl⟩

def Strong (J : Frame C) (x y : V) :=
  (cut J y).card = 3 ∧ cut J y = J.F \ (cut J x ∪ J.Z)

theorem of_good (h : Head J g z)
    (hx : exactRow J g l 3 x) (hy : exactRow J g l 2 y)
    (good : Good l (cut J y).card z.val) : Strong J x y := by
  refine ⟨good.1,?_⟩
  ext t
  by_cases ht : t ∈ J.F
  · obtain ⟨i,rfl⟩ := h.pull ht
    rw [cut_iff J ht,mem_sdiff,mem_union,cut_iff J ht,h.hit,
        ← hy,good.2,← hx]
    simp [ht]
  · simp [cut,ht]

set_option maxHeartbeats 2500000 in
theorem disjointEdges (cert : CertTwo) (hD : Target D) (hno : ¬ D ⊑ Cᶜ)
    (f : Oriented J x y) (t : Oriented J u v)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    Strong J x y := by
  obtain ⟨l,hl,d,hd,hm⟩ := ordered (sep (S:=J.S) J.ht f.e) (sep (S:=J.S) J.ht t.e) J.cf
  obtain ⟨n,ok⟩ := cert (double_mem f.bounds.1 f.bounds.2 t.bounds.1 t.bounds.2 hl)
  obtain ⟨g,z,h,hg⟩ := makeHead J d hd
  have hh (i : Fin 6) : col l i.val = tag (A C J.S x) (A C J.S y) (A C J.S u) (A C J.S v)
      (g (i.castAdd 2)) := by rw [hg]; exact hm i
  obtain ⟨a,b,c,d'⟩ := exactRows h hh
  rcases ok z with good|sol
  · exact of_good h (a x rfl) (b y rfl) good
  have hx := line (j:=10) (p:=3) (q:=3) h (by decide) (a x rfl)
    (iff_of_true (by decide) f.a) (iff_of_true (by decide) f.b)
  have hy := line (j:=11) (p:=3) (q:=3) h (by decide) (b y rfl)
    (iff_of_false (by decide) f.na) (iff_of_false (by decide) f.nb)
  have hu := line (j:=12) (p:=3) (q:=3) h (by decide) (c u rfl)
    (iff_of_true (by decide) t.a) (iff_of_true (by decide) t.b)
  have hv := line (j:=13) (p:=3) (q:=3) h (by decide) (d' v rfl)
    (iff_of_false (by decide) t.na) (iff_of_false (by decide) t.nb)
  let k : Fin 6 → V := ![J.r,J.s,x,y,u,v]
  obtain ⟨nx,xr,xs⟩ := J.out x f.hx
  obtain ⟨ny,yr,ys⟩ := J.out y f.hy
  obtain ⟨nu,ur,us⟩ := J.out u t.hx
  obtain ⟨nv,vr,vs⟩ := J.out v t.hy
  have inj : Function.Injective k := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [k,J.rs,J.rs.symm,f.e.ne,f.e.ne.symm,t.e.ne,t.e.ne.symm,
      xr,xs,yr,ys,ur,us,vr,vs,xr.symm,xs.symm,yr.symm,ys.symm,ur.symm,us.symm,vr.symm,vs.symm,
      xu,xv,yu,yv,xu.symm,xv.symm,yu.symm,yv.symm] at e ⊢
  exfalso
  apply hno
  refine lift h hD sol ⟨k,inj⟩ ?_ ?_ (fun bad => (bad rfl).elim)
  · intro i
    fin_cases i
    · exact J.nr
    · exact J.ns
    · exact nx
    · exact ny
    · exact nu
    · exact nv
  · intro i j
    fin_cases j
    · exact (h.low i).1
    · exact (h.low i).2
    · exact hx i
    · exact hy i
    · exact hu i
    · exact hv i

theorem structural (c₁ : CertOne) (c₂ : CertTwo) (hD : Target D) (hno : ¬ D ⊑ Cᶜ)
    (ha : ∀ T : Finset V, C.IsIndepSet (T : Set V) → T.card ≤ 8)
    (e : Oriented J x y) : Strong J x y := by
  let W := (J.U.erase x).erase y
  have hw : W.card = 9 := by
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨e.e.ne.symm,e.hy⟩),card_erase_of_mem e.hx,J.cu]
  have im : ∃ u ∈ W, ∃ v ∈ W, C.Adj u v := by
    by_contra h
    have hi : C.IsIndepSet (W : Set V) := fun u hu v hv _ a => h ⟨u,hu,v,hv,a⟩
    have := ha W hi
    omega
  obtain ⟨u,hu,v,hv,h⟩ := im
  obtain ⟨uy,h₁⟩ := mem_erase.mp hu
  obtain ⟨ux,hu'⟩ := mem_erase.mp h₁
  obtain ⟨vy,h₂⟩ := mem_erase.mp hv
  obtain ⟨vx,hv'⟩ := mem_erase.mp h₂
  rcases link J c₁ hD hno hu' hv' h with t|t
  · exact disjointEdges c₂ hD hno e t ux.symm vx.symm uy.symm vy.symm
  · exact disjointEdges c₂ hD hno e t vx.symm ux.symm vy.symm uy.symm

end MarkedPair
namespace MarkedPair

open FourRows

def branch (q : Bool) (j : Nat) : Bool := if j = 10 then q else !q

def pathEdge (q : Bool) (z i j : Nat) : Bool :=
  if j < 8 then false else if i < 8 then
    if j < 10 then marked z i j else
      if branch q j then decide (i < 3) else decide (3 ≤ i)
  else if j = 9 then false else if i < 10 then branch q j else decide (i = 10)

def pathWord (q : Bool) (z : Nat) : Nat :=
  if q then
    if z = 3 then 2269781607860 else if z = 4 then 2269781607859 else
      if z = 5 then 2269781607603 else 2308142646451
  else
    if z = 3 then 8068150772144 else if z = 4 then 8068166500784 else
      if z = 5 then 7999463801264 else 5804752290224

set_option maxHeartbeats 2000000 in
theorem pathValid : ∀ q : Bool, ∀ z : Fin 7, 3 ≤ z.val →
    Valid (n:=13) (by decide) 11 mask (pathEdge q z.val) (pathWord q z.val) := by
  decide +kernel

theorem matchingValid :
    Valid (n:=11) (by decide) 11 mask (fun i j => decide (i / 2 = j / 2)) 11649936536080 := by
  decide +kernel

theorem threeThree : layouts 6 10 3 3 0 0 = [[8,8,8,4,4,4]] := by decide +kernel

theorem bits3 : ∀ i : Fin 6, (col [8,8,8,4,4,4] i.val).testBit 3 = true ↔ i.val < 3 := by
  decide

end MarkedPair
namespace MarkedPair

open FourRows SharedNeighbors

variable {C : Graph} {J : Frame C} {x y u v : V} {z : Fin 7} {l : Layout}
  {g : Fin 8 ↪ V} {D : SimpleGraph (Fin 11)}
variable {B : Finset V} {q : Bool}

def Side (J : Frame C) (B : Finset V) (x : V) (q : Bool) : Prop :=
  if q then cut J x = B ∧ ¬ C.Adj J.a x ∧ ¬ C.Adj J.b x
  else Disjoint B (cut J x) ∧ C.Adj J.a x ∧ C.Adj J.b x

theorem lowR (J : Frame C) : C.Adj J.a J.r := (J.er _ (ca J)).mpr (.inl rfl)
theorem lowS (J : Frame C) : C.Adj J.b J.s := (J.es _ (cb J)).mpr (.inl rfl)

theorem rns (J : Frame C) : ¬ C.Adj J.r J.s := by
  intro e
  rcases J.zr with hz|⟨t,ht,hz⟩
  · exact tri J.ht (lowR J) ((J.es _ (ca J)).mpr (.inr (.inr ⟨rfl,hz⟩))) e
  · have hm : t ∈ J.Z := by simp [hz]
    exact tri J.ht ((J.er _ (inS J ht)).mpr (.inr (.inl hm)))
      ((J.es _ (inS J ht)).mpr (.inr (.inl hm))) e

theorem Side.r (h : Side J B x q) (e : C.Adj J.r x) : q = true := by
  cases q with
  | true => rfl
  | false =>
    change _ ∧ C.Adj J.a x ∧ _ at h
    exact (tri J.ht (lowR J) h.2.1 e).elim

theorem Side.s (h : Side J B x q) (e : C.Adj J.s x) : q = true := by
  cases q with
  | true => rfl
  | false =>
    change _ ∧ _ ∧ C.Adj J.b x at h
    exact (tri J.ht (lowS J) h.2.2 e).elim

theorem orderedPair (hu : B ⊆ J.F) (hc : B.card = 3) (hz : Disjoint B J.Z) :
    ∃ g z, Head J g z ∧ 3 ≤ z.val ∧ ∀ i : Fin 8, g i ∈ B ↔ i.val < 3 := by
  let Y := J.F \ B
  have hy : Y ⊆ J.F := sdiff_subset
  have hy' : Y.card = 3 := by unfold Y;rw [card_sdiff_of_subset hu,J.cf,hc]
  have hd : Disjoint B Y := disjoint_left.mpr (fun _ h b => (mem_sdiff.mp b).2 h)
  obtain ⟨l,hl,d,he,hm⟩ := ordered hd (disjoint_empty_right (∅ : Finset V)) J.cf
  rw [inter_eq_right.mpr hu,inter_eq_right.mpr hy,hc,hy',inter_empty,card_empty,threeThree] at hl
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨g,z,h,hg⟩ := makeHead J d he
  have bit (i : Fin 6) : g (i.castAdd 2) ∈ B ↔ i.val < 3 := by
    rw [hg,← bits3 i,col,hm,(tags _ _ _ _ _).1]
  refine ⟨g,z,h,?_,?_⟩
  · by_contra hn
    let j : Fin 6 := ⟨z.val,by omega⟩
    exact disjoint_left.mp hz ((bit j).mpr (by change z.val < 3;omega)) ((h.hit j).mpr rfl)
  · intro i
    rcases (show i.val < 6 ∨ i = 6 ∨ i = 7 by fin_cases i <;> decide) with hi|rfl|rfl
    · exact bit ⟨i.val,hi⟩
    · rw [h.ga]
      exact iff_of_false (mt (fun h => hu h) J.na) (by decide)
    · rw [h.gb]
      exact iff_of_false (mt (fun h => hu h) J.nb) (by decide)

theorem Side.bit (h : Side J B x q) (head : Head J g z)
    (bits : ∀ i : Fin 8, g i ∈ B ↔ i.val < 3) (i : Fin 8) (e : C.Adj (g i) x) :
    (if q then decide (i.val < 3) else decide (3 ≤ i.val)) = true := by
  cases q with
  | true =>
    change cut J x = B ∧ ¬ C.Adj J.a x ∧ ¬ C.Adj J.b x at h
    have hm : g i ∈ J.F := by
      rcases (show i.val < 6 ∨ i = 6 ∨ i = 7 by fin_cases i <;> decide) with hi|rfl|rfl
      · exact head.frame ⟨i.val,hi⟩
      · rw [head.ga] at e;exact (h.2.1 e).elim
      · rw [head.gb] at e;exact (h.2.2 e).elim
    have hx := (cut_iff J hm x).mpr e
    rw [h.1] at hx
    exact decide_eq_true ((bits i).mp hx)
  | false =>
    change Disjoint B (cut J x) ∧ C.Adj J.a x ∧ C.Adj J.b x at h
    apply decide_eq_true
    by_contra hl
    have hlt : i.val < 3 := by omega
    have hi : g i ∈ J.F := head.frame ⟨i.val,by omega⟩
    exact disjoint_left.mp h.1 ((bits i).mpr hlt) ((cut_iff J hi x).mpr e)

end MarkedPair
namespace MarkedPair

open FourRows SharedNeighbors

variable {C : Graph} {J : Frame C} {x y u v : V} {z : Fin 7} {l : Layout}
  {g : Fin 8 ↪ V} {D : SimpleGraph (Fin 11)}
variable {B : Finset V} {q : Bool}
set_option maxHeartbeats 2200000 in
theorem path (hD : Target D) (hx : x ∈ J.U) (hy : y ∈ J.U) (hu : u ∈ J.U)
    (e : C.Adj x y) (f : C.Adj x u) (ne : y ≠ u)
    (hb : B ⊆ J.F) (hc : B.card = 3) (hz : Disjoint B J.Z)
    (sx : Side J B x q) (sy : Side J B y (!q)) (su : Side J B u (!q)) :
    D ⊑ Cᶜ := by
  obtain ⟨g,z,h,hz,bits⟩ := orderedPair hb hc hz
  let k : Fin 5 → V := ![J.r,J.s,x,y,u]
  obtain ⟨nx,xr,xs⟩ := J.out x hx
  obtain ⟨ny,yr,ys⟩ := J.out y hy
  obtain ⟨nu,ur,us⟩ := J.out u hu
  have inj : Function.Injective k := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [k,J.rs,J.rs.symm,e.ne,e.ne.symm,f.ne,f.ne.symm,
      xr,xs,yr,ys,ur,us,xr.symm,xs.symm,yr.symm,ys.symm,ur.symm,us.symm,ne,ne.symm] at eq ⊢
  have kk (i : Fin 5) : k i ∉ J.S := by
    fin_cases i
    · exact J.nr
    · exact J.ns
    · exact nx
    · exact ny
    · exact nu
  obtain ⟨w,gw,kw⟩ := assemble g ⟨k,inj⟩ h.tabs kk
  have low (i : Fin 13) (hi : i.val < 8) : w i = g ⟨i.val,hi⟩ := gw ⟨i.val,hi⟩
  have wr : w 8 = J.r := kw 0
  have ws : w 9 = J.s := kw 1
  have wx : w 10 = x := kw 2
  have wy : w 11 = y := kw 3
  have wu : w 12 = u := kw 4
  refine realize (pathValid q z hz) w ?_ hD
  intro i j hij a
  by_cases hj : j.val < 8
  · have hi : i.val < 8 := by omega
    rw [low i hi,low j hj] at a
    exact (J.hi (h.inside _) (h.inside _) a.ne a).elim
  rw [pathEdge,if_neg hj]
  by_cases hi : i.val < 8
  · rw [if_pos hi]
    rw [low i hi] at a
    rcases (show j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega)
      with rfl|rfl|rfl|rfl|rfl
    · rw [wr] at a;exact (h.low _).1.mpr a
    · rw [ws] at a;exact (h.low _).2.mpr a
    · rw [wx] at a;exact sx.bit h bits _ a
    · rw [wy] at a;exact sy.bit h bits _ a
    · rw [wu] at a;exact su.bit h bits _ a
  rw [if_neg hi]
  rcases (show i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl|rfl|rfl|rfl
  · rw [wr] at a
    rcases (show j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with rfl|rfl|rfl|rfl
    · rw [ws] at a;exact (rns J a).elim
    · rw [wx] at a;exact sx.r a
    · rw [wy] at a;exact sy.r a
    · rw [wu] at a;exact su.r a
  · rw [ws] at a
    rcases (show j = 10 ∨ j = 11 ∨ j = 12 by omega) with rfl|rfl|rfl
    · rw [wx] at a;exact sx.s a
    · rw [wy] at a;exact sy.s a
    · rw [wu] at a;exact su.s a
  · rw [if_neg (by omega : j.val ≠ 9)];rfl
  · obtain rfl : j = 12 := by omega
    rw [wy,wu] at a
    exact (tri J.ht e f a).elim

theorem primary (e : Oriented J x y) : Side J (cut J y) x false := by
  exact ⟨(sep J.ht e.e.symm).mono inter_subset_right inter_subset_right,e.a,e.b⟩

theorem secondary (e : Oriented J x y) : Side J (cut J y) y true := by
  exact ⟨rfl,e.na,e.nb⟩

theorem separated (s : Strong J x y) : Disjoint (cut J y) J.Z := by
  rw [s.2]
  exact disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp h).2 (mem_union_right _ hz))

theorem noPath (c₁ : CertOne) (c₂ : CertTwo) (hD : Target D)
    (ha : ∀ T : Finset V, C.IsIndepSet (T : Set V) → T.card ≤ 8)
    (hno : ¬ D ⊑ Cᶜ) (J : Frame C) : SparseNumbering.Sparse C J.U := by
  intro x hx y hy u hu e f
  by_contra ne
  apply hno
  rcases link J c₁ hD hno hx hy e with p|p <;> rcases link J c₁ hD hno hx hu f with v|v
  · have h := structural c₁ c₂ hD hno ha p
    have h' := structural c₁ c₂ hD hno ha v
    have he : cut J u = cut J y := h'.2.trans h.2.symm
    refine path (q:=false) hD hx hy hu e f ne inter_subset_left h.1 (separated h)
      (primary p) (secondary p) ?_
    change Side J (cut J y) u true
    rw [← he];exact secondary v
  · exact (v.na p.a).elim
  · exact (p.na v.a).elim
  · have h := structural c₁ c₂ hD hno ha p
    exact path (q:=true) hD hx hy hu e f ne inter_subset_left h.1 (separated h)
      (secondary p) (primary p) (primary v)

theorem result (c₁ : CertOne) (c₂ : CertTwo) (hD : Target D)
    (ha : ∀ T : Finset V, C.IsIndepSet (T : Set V) → T.card ≤ 8)
    (J : Frame C) : D ⊑ Cᶜ := by
  by_contra hno
  obtain ⟨w,hw⟩ := SparseNumbering.label (noPath c₁ c₂ hD ha hno J) J.cu
  exact hno (realize matchingValid w (fun i j _ e => decide_eq_true (hw i j e)) hD)

end MarkedPair

open MarkedPair SharedNeighbors in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro C ht _ ha _ hlo hex _ hd
  have hm : Meet C 8 := fun S hS hi r s hr hs hrs hR hT h =>
    hd ⟨S,r,s,hS,hi,hr,hs,hrs,hR,hT,h⟩
  obtain ⟨S,hS,hi,hl⟩ := hex
  obtain ⟨J⟩ := makeFrame ht S hS hi hm (Nat.le_antisymm (hlo S hS hi) hl)
  refine result coveredOne coveredTwo ?_ ha J
  intro i j hij h
  have hz := h.2
  rw [min_eq_left hij.le,max_eq_right hij.le] at hz
  exact hz
