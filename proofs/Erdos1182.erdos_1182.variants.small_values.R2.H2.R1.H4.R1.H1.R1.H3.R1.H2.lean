import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H3_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H1.R1.H3.R1
-- Credit: @Polymath45
-- H2 := ∀ m : Fin 4, 2 ≤ m.val → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →     (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9) →     (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23))) →     (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤2) →     (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧ (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card=2) →     (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card=2 → ∀ u∉S, (S.filter (C.Adj u)).card≠3) →     (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ


/-!
Take the two vertices r,s of low attachment. Among the other twelve exterior
vertices there is an edge xy. Their supports X and Y in the independent set
are disjoint, so they have ordered sizes (4,4) or (4,5). Each low vertex is
adjacent to at most one of x,y. Enlarge each low support to two points in
the complement of the support of that neighbor, or anywhere if there is no
such neighbor.

Sort the independent set by incidence with X,Y and the two enlarged supports,
in that order. Counting the four bits gives just 66 possible lists. For
each list and possible adjacencies to x and y, explicit placements for
the last two masks are checked by kernel reduction. If r,s are adjacent
to the same high vertex then they are nonadjacent to each other. Otherwise
we allow their edge unconditionally. Each table entry packs the placements
in 48-bit words, with four bits per target label.

The high-pair existence and concatenation arguments adapt our earlier
three-low-vertex proof. The sorted four-support enumeration is new here.
-/
open Finset SimpleGraph
open scoped Classical

namespace TwoLow

abbrev Layout := List Nat

def bit (k i : Nat) : Nat := (k.testBit i).toNat

def layouts : Nat → Nat → Nat → Nat → Nat → Nat → List Layout
  | 0, _, a, b, r, s => if a+b+r+s = 0 then [[]] else []
  | n+1, cap, a, b, r, s =>
    if n+1 < a+b ∨ n+1 < r ∨ n+1 < s then [] else
    (List.range (cap+1)).flatMap fun k =>
      if bit k 3 ≤ a ∧ bit k 2 ≤ b ∧ bit k 1 ≤ r ∧ bit k 0 ≤ s then
        (layouts n k (a - bit k 3) (b - bit k 2) (r - bit k 1) (s - bit k 0)).map (k :: ·)
      else []

def allLayouts := layouts 9 11 4 4 2 2 ++ layouts 9 11 4 5 2 2

abbrev Fits (l : Layout) (i p : Nat) : Prop :=
  ∀ k ∈ l, k.testBit i = true →
    (p = 1 → k.testBit 3 = false) ∧ (p = 2 → k.testBit 2 = false)

def allow (l : Layout) (p q i j : Nat) : Bool :=
  if i < 9 then
    if j < 9 then false
    else (l[i]?.getD 0).testBit (if j = 9 then 1 else if j = 10 then 0 else if j = 11 then 3 else 2)
  else if j = 10 then decide (p = 0 ∨ p ≠ q)
  else if i = 9 then decide (p = j-10)
  else if i = 10 then decide (q = j-10)
  else true

def value (m : Nat) : Nat :=
  if m = 2 then 604831853708092460023990 else 40564825856395375891792278241302

def index (n p q : Nat) (m : Fin 4) (i : Fin 12) : Fin 13 :=
  ⟨((n >>> (48*(6*p+2*q+(m.val-2))+4*i.val)) % 16) % 13, Nat.mod_lt _ (by decide)⟩

abbrev Valid (l : Layout) (n : Nat) : Prop :=
  ∀ (p q : Fin 3), Fits l 1 p.val → Fits l 0 q.val →
    ∀ m : Fin 4, 2 ≤ m.val → ∀ i j : Fin 12, i < j →
      index n p.val q.val m i ≠ index n p.val q.val m j ∧
      ((value m.val).testBit (i.val*12+j.val) = false →
        allow l p.val q.val (min (index n p.val q.val m i).val (index n p.val q.val m j).val)
          (max (index n p.val q.val m i).val (index n p.val q.val m j).val) = false)

abbrev Checked (s : List (Layout × Nat)) : Prop :=
  ∀ p ∈ s, Valid p.1 p.2

theorem both {s t} (h : Checked s) (k : Checked t) : Checked (s ++ t) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

def part0 : List (Layout × Nat) :=
  [([8, 8, 8, 8, 6, 5, 4, 4, 3],0x3210a87965c432107a86954c37265c180a4932710689ac5400000000000000000000000037265c180a4932710689ac5453721b68a904763542a89b10),
   ([8, 8, 8, 8, 6, 5, 5, 4, 2],0x3210876a59c432107865a94c3210876a59c432107865a94c0000000000000000000000003210876a59c432107865a94c83721b6a940532107865a94c),
   ([8, 8, 8, 8, 6, 6, 5, 4, 1],0x328a167059c4321078a6954c321087596ac4321078a6954c000000000000000000000000321087596ac4321078a6954c53721b8a9406321078a6954c),
   ([8, 8, 8, 8, 6, 6, 5, 5, 0],0x8321076a59c483217a60954c8321076a59c4832517c06a940000000000000000000000008321076a59c4832517c06a9453821b7a9406832517c06a94)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart0 : Checked part0 := by decide +kernel

def part1 : List (Layout × Nat) :=
  [([8, 8, 8, 8, 7, 4, 4, 4, 3],0x3210a87964c5321a7086954c37265c180a49327106a98c5400000000000000000000000037265c180a49327106a98c5473621b5a8904327106a98c54),
   ([8, 8, 8, 8, 7, 5, 4, 4, 2],0x3210876a59c432107865a94c3210876a59c432107865a94c0000000000000000000000003210876a59c432107865a94c53721b64a908763582a49b10),
   ([8, 8, 8, 8, 7, 6, 4, 4, 1],0x321087695ac4321078659a4c321087695ac4321078659a4c000000000000000000000000321087695ac4321078659a4c83721b64a905763852a49b10),
   ([8, 8, 8, 8, 7, 6, 5, 4, 0],0x8321076a59c4832a1067954c8321076a59c4832610a957c40000000000000000000000008321076a59c4832610a957c463821b74a905873652a49b10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart1 : Checked part1 := by decide +kernel

def part2 : List (Layout × Nat) :=
  [([8, 8, 8, 8, 7, 7, 4, 4, 0],0x8321076a59c4832a1057964c8321076a59c4832710a956c40000000000000000000000008321076a59c4832710a956c483721b6a5904832710a956c4),
   ([9, 8, 8, 8, 6, 4, 4, 4, 3],0x73621b50489a7635428a0b1900000000000000000000000037265c180a4932710689ac5473621b58490a7635428a9b1000000000000000000000000073621b58490a7635428a9b10),
   ([9, 8, 8, 8, 6, 5, 4, 4, 2],0x32107a856c9432170a9865c4000000000000000000000000000000000000000000000000786439521ba0763582a49b10),
   ([9, 8, 8, 8, 6, 6, 4, 4, 1],0x73621b50489a763852a40b1900000000000000000000000032180a7965c4321870a6954c756439821ba0763852a49b10000000000000000000000000756439821ba0763852a49b10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart2 : Checked part2 := by decide +kernel

def part3 : List (Layout × Nat) :=
  [([9, 8, 8, 8, 6, 6, 5, 4, 0],0x832107596ac4832170a6954c000000000000000000000000000000000000000000000000857439621ba0873652a49b10),
   ([9, 8, 8, 8, 7, 4, 4, 4, 2],0x37265c180a49327016a98c5400000000000000000000000000000000000000000000000073621b54890a7635824a9b10),
   ([9, 8, 8, 8, 7, 6, 4, 4, 0],0x832107695ac4832170659a4c00000000000000000000000000000000000000000000000083721b64590a8736524a9b10),
   ([9, 9, 8, 8, 6, 4, 4, 4, 2],0x7658493a21b076853421a90b00000000000000000000000031207a865c9432781690ac547658493a21b076583492a10b0000000000000000000000007658493a21b076583492a10b)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart3 : Checked part3 := by decide +kernel

def part4 : List (Layout × Nat) :=
  [([9, 9, 8, 8, 6, 6, 4, 4, 0],0x8765493a21b087563421a90b00000000000000000000000083210a7965c4832170a6954c8765493a21b087653492a10b0000000000000000000000008765493a21b087653492a10b),
   ([10, 8, 8, 8, 5, 4, 4, 4, 3],0x73621b5048a9763542890b1a73621b584a0976354289ab1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037265c18094a3271068a9c5473621b584a0976354289ab10),
   ([10, 8, 8, 8, 5, 5, 4, 4, 2],0x73621b5048a9763852940b1a75643a821b9076385294ab100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003218097a65c432187096a54c75643a821b9076385294ab10),
   ([10, 8, 8, 8, 6, 5, 4, 4, 1],0x32187a056c9432178a9065c478653a421b9076348295ab10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart4 : Checked part4 := by decide +kernel

def part5 : List (Layout × Nat) :=
  [([10, 8, 8, 8, 6, 5, 5, 4, 0],0x8321076a59c483217065a94c86753a421b9087346295ab10),
   ([10, 8, 8, 8, 7, 4, 4, 4, 1],0x37265c108a49327816a90c5473621b548a0976358249ab10),
   ([10, 8, 8, 8, 7, 5, 4, 4, 0],0x8321076a59c483217065a94c83721b645a0987365249ab10),
   ([10, 9, 8, 8, 4, 4, 4, 4, 3],0x7654a83921b076543a82910b00000000000000000000000073621b584a0976354289ab1000000000000000000000000000000000000000000000000000000000000000000000000073621b584a0976354289ab1000000000000000000000000073621b584a0976354289ab10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart5 : Checked part5 := by decide +kernel

def part6 : List (Layout × Nat) :=
  [([10, 9, 8, 8, 5, 4, 4, 4, 2],0x76543a812b9076534a9821b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076543a812b9076534a9821b0),
   ([10, 9, 8, 8, 6, 4, 4, 4, 1],0x76583a412b9076538a9421b000000000000000000000000076583a412b9076538a9421b0),
   ([10, 9, 8, 8, 6, 5, 4, 4, 0],0x87653a412b9087635a9421b0),
   ([10, 9, 8, 8, 7, 4, 4, 4, 0],0x83721b645a0987365249ab10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart6 : Checked part6 := by decide +kernel

def part7 : List (Layout × Nat) :=
  [([10, 9, 9, 8, 4, 4, 4, 4, 2],0x7654832a19b076543821a90b0000000000000000000000007654832a19b076543821a90b0000000000000000000000000000000000000000000000000000000000000000000000007654832a19b076543821a90b0000000000000000000000007654832a19b076543821a90b),
   ([10, 9, 9, 8, 6, 4, 4, 4, 0],0x8765432a19b087653421a90b0000000000000000000000008765432a19b087653421a90b),
   ([10, 10, 8, 8, 5, 4, 4, 4, 1],0x76584a3921b0768534219a0b76584a3921b0765834a2910b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000312079865ca4327816a09c5476584a3921b0765834a2910b),
   ([10, 10, 8, 8, 5, 5, 4, 4, 0],0x87654a3921b0875634219a0b87654a3921b0876534a2910b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008321097a65c483217096a54c87654a3921b0876534a2910b)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart7 : Checked part7 := by decide +kernel

def part8 : List (Layout × Nat) :=
  [([10, 10, 9, 8, 4, 4, 4, 4, 1],0x768a523419b0765438a2910b000000000000000000000000765483192ab0765438a2910b000000000000000000000000000000000000000000000000000000000000000000000000765483192ab0765438a2910b000000000000000000000000765483192ab0765438a2910b),
   ([10, 10, 9, 8, 5, 4, 4, 4, 0],0x876543192ab0876534a2910b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876543192ab0876534a2910b),
   ([10, 10, 9, 9, 4, 4, 4, 4, 0],0x8765432a19b087653a24910b0000000000000000000000008765432a19b0876153b42a900000000000000000000000000000000000000000000000000000000000000000000000008765432a19b0876153b42a900000000000000000000000008765432a19b0876153b42a90),
   ([11, 8, 8, 8, 4, 4, 4, 4, 3],0x7654a83920b1765a3482910b00000000000000000000000073621b584a09763542a98b1000000000000000000000000000000000000000000000000000000000000000000000000073621b584a09763542a98b1000000000000000000000000073621b584a09763542a98b10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart8 : Checked part8 := by decide +kernel

def part9 : List (Layout × Nat) :=
  [([11, 8, 8, 8, 5, 4, 4, 4, 2],0x73621b584a09763452a98b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073621b584a09763452a98b10),
   ([11, 8, 8, 8, 6, 4, 4, 4, 1],0x73621b548a09763852a94b1000000000000000000000000073621b548a09763852a94b10),
   ([11, 8, 8, 8, 6, 5, 4, 4, 0],0x83721b645a09873562a94b10),
   ([11, 8, 8, 8, 7, 4, 4, 4, 0],0x83721b645a09873652a94b10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart9 : Checked part9 := by decide +kernel

def part10 : List (Layout × Nat) :=
  [([11, 9, 8, 8, 4, 4, 4, 4, 2],0x7654832a19b076543821a90b0000000000000000000000007654832a19b076543821a90b0000000000000000000000000000000000000000000000000000000000000000000000007654832a19b076543821a90b0000000000000000000000007654832a19b076543821a90b),
   ([11, 9, 8, 8, 6, 4, 4, 4, 0],0x8765432a19b087653421a90b0000000000000000000000008765432a19b087653421a90b),
   ([11, 10, 8, 8, 4, 4, 4, 4, 1],0x765483291ab0765438219a0b000000000000000000000000765483291ab0765438219a0b000000000000000000000000000000000000000000000000000000000000000000000000765483291ab0765438219a0b000000000000000000000000765483291ab0765438219a0b),
   ([11, 10, 8, 8, 5, 4, 4, 4, 0],0x876543291ab0876534219a0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876543291ab0876534219a0b)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart10 : Checked part10 := by decide +kernel

def part11 : List (Layout × Nat) :=
  [([11, 10, 9, 8, 4, 4, 4, 4, 0],0x8765432a19b0876a5423910b0000000000000000000000008765432a19b0876254a913b00000000000000000000000000000000000000000000000000000000000000000000000008765432a19b0876254a913b00000000000000000000000008765432a19b0876254a913b0),
   ([11, 11, 8, 8, 4, 4, 4, 4, 0],0x8765432a19b0876a5413920b0000000000000000000000008765432a19b0876354a912b00000000000000000000000000000000000000000000000000000000000000000000000008765432a19b0876354a912b00000000000000000000000008765432a19b0876354a912b0),
   ([8, 8, 8, 8, 6, 6, 5, 5, 4],0x3210a78956c432107a68954c73821b50a694321507c86a9400000000000000000000000053821b7094a6321507c86a9453821b7a9406321507c86a94),
   ([8, 8, 8, 8, 7, 6, 5, 4, 4],0x3210a68974c5321a8067954c83721b506a94873652a41b0900000000000000000000000083721b6059a4873562941b0a63821b74a905873652a49b10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart11 : Checked part11 := by decide +kernel

def part12 : List (Layout × Nat) :=
  [([8, 8, 8, 8, 7, 7, 4, 4, 4],0x3210a58974c6321a8057964c83721b605a94328107a95c6400000000000000000000000083721b6059a4328107a95c6483721b6a5904328107a95c64),
   ([9, 8, 8, 8, 6, 6, 5, 4, 4],0x83721b50469a873652a40b19000000000000000000000000000000000000000000000000857439621ba0873652a49b10),
   ([9, 8, 8, 8, 7, 6, 4, 4, 4],0x83721b60549a8736524a0b1900000000000000000000000000000000000000000000000083721b64590a8736524a9b10),
   ([9, 9, 8, 8, 6, 6, 4, 4, 4],0x8765493a21b087563421a90b0000000000000000000000008765493a21b087563421a90b8765493a21b087653492a10b0000000000000000000000008765493a21b087653492a10b)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart12 : Checked part12 := by decide +kernel

def part13 : List (Layout × Nat) :=
  [([10, 8, 8, 8, 6, 5, 5, 4, 4],0x83721b6054a9873462950b1a86753a421b9087346295ab10),
   ([10, 8, 8, 8, 7, 5, 4, 4, 4],0x83721b6054a9873652490b1a83721b645a0987365249ab10),
   ([10, 9, 8, 8, 6, 5, 4, 4, 4],0x87653a412b9087635a9421b0),
   ([10, 9, 8, 8, 7, 4, 4, 4, 4],0x83721b645a0987365249ab10)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart13 : Checked part13 := by decide +kernel

def part14 : List (Layout × Nat) :=
  [([10, 9, 9, 8, 6, 4, 4, 4, 4],0x8765432a19b087653421a90b0000000000000000000000008765432a19b087653421a90b),
   ([10, 10, 8, 8, 5, 5, 4, 4, 4],0x87654a3921b0875634219a0b87654a3921b0876534a2910b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087654a3921b0875634219a0b87654a3921b0876534a2910b),
   ([10, 10, 9, 8, 5, 4, 4, 4, 4],0x876543192ab0876534a2910b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876543192ab0876534a2910b),
   ([10, 10, 9, 9, 4, 4, 4, 4, 4],0x8765432a19b087653a24910b0000000000000000000000008765432a19b0876153b42a900000000000000000000000000000000000000000000000000000000000000000000000008765432a19b0876153b42a900000000000000000000000008765432a19b0876153b42a90)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart14 : Checked part14 := by decide +kernel

def part15 : List (Layout × Nat) :=
  [([11, 8, 8, 8, 6, 5, 4, 4, 4],0x83721b645a09873562a94b10),
   ([11, 8, 8, 8, 7, 4, 4, 4, 4],0x83721b645a09873652a94b10),
   ([11, 9, 8, 8, 6, 4, 4, 4, 4],0x8765432a19b087653421a90b0000000000000000000000008765432a19b087653421a90b),
   ([11, 10, 8, 8, 5, 4, 4, 4, 4],0x876543291ab0876534219a0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876543291ab0876534219a0b)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart15 : Checked part15 := by decide +kernel

def part16 : List (Layout × Nat) :=
  [([11, 10, 9, 8, 4, 4, 4, 4, 4],0x8765432a19b0876a5423910b0000000000000000000000008765432a19b0876254a913b00000000000000000000000000000000000000000000000000000000000000000000000008765432a19b0876254a913b00000000000000000000000008765432a19b0876254a913b0),
   ([11, 11, 8, 8, 4, 4, 4, 4, 4],0x8765432a19b0876a5413920b0000000000000000000000008765432a19b0876354a912b00000000000000000000000000000000000000000000000000000000000000000000000008765432a19b0876354a912b00000000000000000000000008765432a19b0876354a912b0)]
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 5000 in
theorem hpart16 : Checked part16 := by decide +kernel

def table := ((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ part7))) ++ (((part8 ++ part9) ++ (part10 ++ part11)) ++ ((part12 ++ part13) ++ (part14 ++ (part15 ++ part16)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem same : table.map Prod.fst = allLayouts := by decide +kernel

theorem allChecked : Checked table := (both (both (both (both hpart0 hpart1) (both hpart2 hpart3)) (both (both hpart4 hpart5) (both hpart6 hpart7))) (both (both (both hpart8 hpart9) (both hpart10 hpart11)) (both (both hpart12 hpart13) (both hpart14 (both hpart15 hpart16)))))

theorem covered {r : Layout} (hr : r ∈ allLayouts) : ∃ n, Valid r n := by
  rw [← same] at hr
  obtain ⟨⟨r',n⟩,hn,h⟩ := List.mem_map.mp hr
  subst r
  exact ⟨n,allChecked _ hn⟩

end TwoLow

namespace TwoLow

abbrev V := Fin 23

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
theorem arrange (hxy : Disjoint X Y) (R T U : Finset V) (cap : ℕ)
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
    have hb : (U ∩ R).card ≤ U.card := card_le_card inter_subset_left
    have hd : (U ∩ T).card ≤ U.card := card_le_card inter_subset_left
    have he := card_erase_add_one hi
    rw [← he,layouts,if_neg (by omega),List.map_cons]
    refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le (hc i hi)),?_⟩
    rw [if_pos ⟨bX,bY,bR,bT⟩]
    rw [eX,eY,eR,eT] at hL
    exact List.mem_map.mpr ⟨_,hL,rfl⟩

theorem ordered (hxy : Disjoint X Y) (hx : X ⊆ S) (hy : Y ⊆ S)
    (hr : R ⊆ S) (ht : T ⊆ S) (hS : S.card = 9) (hX : X.card = 4)
    (hY : Y.card = 4 ∨ Y.card = 5) (hR : R.card = 2) (hT : T.card = 2) :
    ∃ l ∈ allLayouts, ∃ g : Fin 9 ↪ V, univ.map g = S ∧
      (∀ i : Fin 9, (l[i.val]?.getD 0) = tag X Y R T (g i)) ∧
      (∀ k ∈ l, ∃ i, k = tag X Y R T i) := by
  have hb (i : V) (_ : i ∈ S) : tag X Y R T i ≤ 11 := by
    by_cases hi : i ∈ X
    · have hn := disjoint_left.mp hxy hi
      simp [tag,hi,hn]
      split_ifs <;> decide
    · simp [tag,hi]
      split_ifs <;> decide
  obtain ⟨l,hn,hs,hL⟩ := arrange hxy R T S 11 hb
  rw [inter_eq_right.mpr hx,inter_eq_right.mpr hy,inter_eq_right.mpr hr,
      inter_eq_right.mpr ht,hS,hX,hR,hT] at hL
  have hl : l.length = 9 := by rw [← List.toFinset_card_of_nodup hn,hs,hS]
  let g : Fin 9 ↪ V := ⟨fun i => l.get (i.cast hl.symm),
    (List.nodup_iff_injective_get.mp hn).comp (Fin.cast_injective _)⟩
  refine ⟨l.map (tag X Y R T),?_,g,?_,?_,?_⟩
  · apply List.mem_append.mpr
    rcases hY with h|h
    · rw [h] at hL; exact .inl hL
    · rw [h] at hL; exact .inr hL
  · refine eq_of_subset_of_card_le ?_ (by simp [hS])
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [← hs]
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  · intro i
    have h : i.val < l.length := by omega
    rw [List.getElem?_map,List.getElem?_eq_getElem h]
    rfl
  · intro k hk
    obtain ⟨i,_,e⟩ := List.mem_map.mp hk
    exact ⟨i,e.symm⟩

end TwoLow

namespace TwoLow

noncomputable def A (C : SimpleGraph V) (S : Finset V) (x : V) := S.filter (C.Adj x)
noncomputable def L (C : SimpleGraph V) (S : Finset V) := (univ \ S).filter (fun x => (A C S x).card ≤ 2)
noncomputable def T (C : SimpleGraph V) (S : Finset V) := (univ \ S).filter (fun x => (A C S x).card = 3)

variable {C : SimpleGraph V} {S : Finset V} {r s t a b c d x y : V}

theorem tri (ht : C.CliqueFree 3) (hrs : C.Adj r s) (hra : C.Adj r a) (hsa : C.Adj s a) :
    False :=
  ht _ (is3Clique_triple_iff.mpr ⟨hrs,hra,hsa⟩)

theorem sep (ht : C.CliqueFree 3) (hrs : C.Adj r s) :
    Disjoint (A C S r) (A C S s) :=
  disjoint_left.mpr (fun _ ha hb => tri ht hrs (mem_filter.mp ha).2 (mem_filter.mp hb).2)

structure Pair (C : SimpleGraph V) (S : Finset V) (x y : V) : Prop where
  nx : x ∉ S
  ny : y ∉ S
  hx : 4 ≤ (A C S x).card
  hy : 4 ≤ (A C S y).card
  e : C.Adj x y

theorem Pair.flip (p : Pair C S x y) : Pair C S y x :=
  ⟨p.ny,p.nx,p.hy,p.hx,p.e.symm⟩

theorem findPair (hα : ∀ U : Finset V, C.IsIndepSet (U : Set V) → U.card ≤ 9)
    (hS : S.card = 9) (hL : (L C S).card + (T C S).card ≤ 4) :
    ∃ x y, Pair C S x y := by
  let F := S ∪ (L C S ∪ T C S)
  let D := univ \ F
  have hbound : F.card ≤ 13 := by
    have h₁ := card_union_le S (L C S ∪ T C S)
    have h₂ := card_union_le (L C S) (T C S)
    unfold F
    omega
  have hlarge : 10 ≤ D.card := by
    have h : (univ : Finset V).card ≤ D.card + F.card := card_le_card_sdiff_add_card
    rw [show (univ : Finset V).card = 23 by simp [V]] at h
    omega
  have high (v : V) (hv : v ∈ D) : v ∉ S ∧ 4 ≤ (A C S v).card := by
    have hF := (mem_sdiff.mp hv).2
    have hS' : v ∉ S := fun h => hF (mem_union_left _ h)
    have hh : v ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hS'⟩
    have h₂ : ¬ (A C S v).card ≤ 2 :=
      fun h => hF (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hh,h⟩)))
    have h₃ : (A C S v).card ≠ 3 :=
      fun h => hF (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hh,h⟩)))
    exact ⟨hS', by omega⟩
  by_contra h
  have hi : C.IsIndepSet (D : Set V) := by
    intro x hx y hy _ e
    exact h ⟨x,y,(high x hx).1,(high y hy).1,(high x hx).2,(high y hy).2,e⟩
  exact (show ¬ D.card ≤ 9 by omega) (hα D hi)

structure Flag (C : SimpleGraph V) (S : Finset V) (r x y : V) (p : Fin 3) (R : Finset V) : Prop where
  xif : C.Adj r x ↔ p.val = 1
  yif : C.Adj r y ↔ p.val = 2
  sub : A C S r ⊆ R
  setsub : R ⊆ S
  size : R.card = 2
  ax : p.val = 1 → Disjoint R (A C S x)
  ay : p.val = 2 → Disjoint R (A C S y)

theorem widen (hS : S.card = 9) {Z : Finset V} (hZ : Z ⊆ S) (hz : Z.card ≤ 5)
    (h : (A C S r).card ≤ 2) (hd : Disjoint (A C S r) Z) :
    ∃ R, A C S r ⊆ R ∧ R ⊆ S ∧ R.card = 2 ∧ Disjoint R Z := by
  have ha : A C S r ⊆ S \ Z := fun _ hi => mem_sdiff.mpr
    ⟨(mem_filter.mp hi).1,disjoint_left.mp hd hi⟩
  have hb : 2 ≤ (S \ Z).card := by rw [card_sdiff_of_subset hZ]; omega
  obtain ⟨R,hr,hR,k⟩ := exists_subsuperset_card_eq ha h hb
  exact ⟨R,hr,hR.trans sdiff_subset,k,disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (hR hi)).2)⟩

theorem flag (ht : C.CliqueFree 3) (hS : S.card = 9)
    (e : C.Adj x y) (hx : (A C S x).card ≤ 5) (hy : (A C S y).card ≤ 5)
    (hr : r ∈ L C S) : ∃ p R, Flag C S r x y p R := by
  have h : (A C S r).card ≤ 2 := (mem_filter.mp hr).2
  by_cases a : C.Adj r x
  · have b := tri ht e a.symm
    obtain ⟨R,h₁,h₂,h₃,h₄⟩ := widen hS (filter_subset _ _) hx h (sep ht a)
    exact ⟨1,R,⟨iff_of_true a rfl,iff_of_false (fun h' => b h'.symm) (by decide),
      h₁,h₂,h₃,fun _ => h₄,fun he => False.elim ((by decide : (1 : Fin 3).val ≠ 2) he)⟩⟩
  by_cases b : C.Adj r y
  · obtain ⟨R,h₁,h₂,h₃,h₄⟩ := widen hS (filter_subset _ _) hy h (sep ht b)
    exact ⟨2,R,⟨iff_of_false a (by decide),iff_of_true b rfl,
      h₁,h₂,h₃,fun he => False.elim (by exact (by decide : (2 : Fin 3).val ≠ 1) he),
      fun _ => h₄⟩⟩
  obtain ⟨R,h₁,h₂,h₃,_⟩ := widen hS (empty_subset S) (by simp) h (disjoint_empty_right _)
  exact ⟨0,R,⟨iff_of_false a (by decide),iff_of_false b (by decide),h₁,h₂,h₃,
    fun he => False.elim ((by decide : (0 : Fin 3).val ≠ 1) he),
    fun he => False.elim ((by decide : (0 : Fin 3).val ≠ 2) he)⟩⟩

theorem orient (ht : C.CliqueFree 3) (hS : S.card = 9) (P : Pair C S x y) :
    ∃ a b, Pair C S a b ∧ (A C S a).card = 4 ∧
      ((A C S b).card = 4 ∨ (A C S b).card = 5) := by
  have hxy : (A C S x).card + (A C S y).card ≤ 9 := by
    rw [← card_union_of_disjoint (sep ht P.e)]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hS.le
  have hx := P.hx
  have hy := P.hy
  by_cases h : (A C S x).card = 4
  · exact ⟨x,y,P,h,by omega⟩
  · exact ⟨y,x,P.flip,by omega,by omega⟩

theorem outside (hr : r ∈ L C S) (hs : s ∈ L C S) (hrs : r ≠ s) (P : Pair C S x y) :
    ∃ h : Fin 4 ↪ V, (∀ i, h i ∉ S) ∧ h 0 = r ∧ h 1 = s ∧ h 2 = x ∧ h 3 = y := by
  have ne {u v : V} (hu : u ∈ L C S) (hv : 4 ≤ (A C S v).card) : u ≠ v := by
    rintro rfl
    have h₂ : (A C S u).card ≤ 2 := (mem_filter.mp hu).2
    omega
  have hxy := P.e.ne
  have hrx := ne hr P.hx
  have hry := ne hr P.hy
  have hsx := ne hs P.hx
  have hsy := ne hs P.hy
  let h : Fin 4 → V := ![r,s,x,y]
  have hi : Function.Injective h := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp [h,hrs,hxy,hrx,hry,hsx,hsy,hrs.symm,hxy.symm,
        hrx.symm,hry.symm,hsx.symm,hsy.symm] at e ⊢
  refine ⟨⟨h,hi⟩,?_,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact (mem_sdiff.mp (mem_filter.mp hr).1).2
  · exact (mem_sdiff.mp (mem_filter.mp hs).1).2
  · exact P.nx
  · exact P.ny

-- The concatenation uses the Fin.addCases construction from packed_app_left,
-- due to @kumagi in https://github.com/lefttosolve2/open-math-agents/pull/366712.
theorem appendFour (g : Fin 9 ↪ V) (h : Fin 4 ↪ V)
    (hg : univ.map g = S) (hh : ∀ i, h i ∉ S) :
    ∃ f : Fin 13 ↪ V, (∀ i, f (Fin.castAdd 4 i) = g i) ∧
      (∀ j, f (Fin.natAdd 9 j) = h j) := by
  have ne (i : Fin 9) (j : Fin 4) : g i ≠ h j := by
    intro e
    apply hh j
    rw [← hg]
    exact mem_map.mpr ⟨i,mem_univ _,e⟩
  let f : Fin 13 → V := fun i => Fin.addCases (m:=9) (n:=4) (motive:=fun _ => V) g h i
  have hl (i : Fin 9) : f (i.castAdd 4) = g i := Fin.addCases_left _
  have hr (i : Fin 4) : f (Fin.natAdd 9 i) = h i := Fin.addCases_right _
  refine ⟨⟨f,?_⟩,hl,hr⟩
  intro i j e
  cases i using Fin.addCases (m:=9) (n:=4) <;> cases j using Fin.addCases (m:=9) (n:=4)
  · rw [hl,hl] at e
    exact congrArg (Fin.castAdd 4) (g.injective e)
  · rw [hl,hr] at e
    exact (ne _ _ e).elim
  · rw [hr,hl] at e
    exact (ne _ _ e.symm).elim
  · rw [hr,hr] at e
    exact congrArg (Fin.natAdd 9) (h.injective e)

variable {R W : Finset V} {p q : Fin 3} {l : Layout}

theorem fit (a : Flag C S r x y p R) (b : Flag C S s x y q W)
    (h : ∀ k ∈ l, ∃ i, k = tag (A C S x) (A C S y) R W i) :
    Fits l 1 p.val ∧ Fits l 0 q.val := by
  constructor
  · intro k hk hh
    obtain ⟨i,rfl⟩ := h k hk
    obtain ⟨hx,hy,hr,_⟩ := tags (A C S x) (A C S y) R W i
    have hi := hr.mp hh
    exact ⟨fun he => Bool.eq_false_iff.mpr (mt hx.mp (disjoint_left.mp (a.ax he) hi)),
      fun he => Bool.eq_false_iff.mpr (mt hy.mp (disjoint_left.mp (a.ay he) hi))⟩
  · intro k hk hh
    obtain ⟨i,rfl⟩ := h k hk
    obtain ⟨hx,hy,_,hs⟩ := tags (A C S x) (A C S y) R W i
    have hi := hs.mp hh
    exact ⟨fun he => Bool.eq_false_iff.mpr (mt hx.mp (disjoint_left.mp (b.ax he) hi)),
      fun he => Bool.eq_false_iff.mpr (mt hy.mp (disjoint_left.mp (b.ay he) hi))⟩

set_option maxHeartbeats 1200000 in
theorem upper (ht : C.CliqueFree 3) (hind : C.IsIndepSet (S : Set V))
    (a : Flag C S r x y p R) (b : Flag C S s x y q W)
    (g : Fin 9 ↪ V) (hg : univ.map g = S)
    (hed : ∀ i : Fin 9, (l[i.val]?.getD 0) = tag (A C S x) (A C S y) R W (g i))
    (f : Fin 13 ↪ V) (fg : ∀ i, f (Fin.castAdd 4 i) = g i)
    (fr : f 9 = r) (fs : f 10 = s) (fx : f 11 = x) (fy : f 12 = y) :
    ∀ i j : Fin 13, i < j → C.Adj (f i) (f j) → allow l p.val q.val i.val j.val = true := by
  have pull (i : Fin 13) (hi : i.val < 9) : g ⟨i.val,hi⟩ = f i := (fg ⟨i.val,hi⟩).symm
  have member (i : Fin 13) (hi : i.val < 9) : f i ∈ S := by
    rw [← hg]
    exact mem_map.mpr ⟨_,mem_univ _,pull i hi⟩
  have hit (i : Fin 13) (hi : i.val < 9) :
      l[i.val]?.getD 0 = tag (A C S x) (A C S y) R W (f i) := by
    rw [← pull i hi]
    exact hed ⟨i.val,hi⟩
  intro i j hij e
  by_cases hi : i.val < 9
  · rw [allow,if_pos hi,hit i hi]
    obtain ⟨hx,hy,hr,hs⟩ := tags (A C S x) (A C S y) R W (f i)
    rcases (show j.val < 9 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with hj|rfl|rfl|rfl|rfl
    · exact (hind (member i hi) (member j hj) e.ne e).elim
    · rw [fr] at e
      exact hr.mpr (a.sub (mem_filter.mpr ⟨member i hi,e.symm⟩))
    · rw [fs] at e
      exact hs.mpr (b.sub (mem_filter.mpr ⟨member i hi,e.symm⟩))
    · rw [fx] at e
      exact hx.mpr (mem_filter.mpr ⟨member i hi,e.symm⟩)
    · rw [fy] at e
      exact hy.mpr (mem_filter.mpr ⟨member i hi,e.symm⟩)
  rcases (show i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl|rfl|rfl
  · rw [fr] at e
    rcases (show j = 10 ∨ j = 11 ∨ j = 12 by omega) with rfl|rfl|rfl
    · rw [fs] at e
      apply decide_eq_true
      by_cases h : p.val = 0
      · exact .inl h
      refine .inr fun eq => ?_
      rcases (show p.val = 1 ∨ p.val = 2 by omega) with k|k
      · exact tri ht e (a.xif.mpr k) (b.xif.mpr (eq.symm.trans k))
      · exact tri ht e (a.yif.mpr k) (b.yif.mpr (eq.symm.trans k))
    · rw [fx] at e
      exact decide_eq_true (a.xif.mp e)
    · rw [fy] at e
      exact decide_eq_true (a.yif.mp e)
  · rw [fs] at e
    rcases (show j = 11 ∨ j = 12 by omega) with rfl|rfl
    · rw [fx] at e
      exact decide_eq_true (b.xif.mp e)
    · rw [fy] at e
      exact decide_eq_true (b.yif.mp e)
  · obtain rfl : j = 12 := by omega
    rfl

theorem realize {D : SimpleGraph (Fin 12)} {m : Fin 4} {n : ℕ} (hm : 2 ≤ m.val)
    (hvalid : Valid l n) (hp : Fits l 1 p.val) (hq : Fits l 0 q.val) (f : Fin 13 ↪ V)
    (hallow : ∀ i j : Fin 13, i < j → C.Adj (f i) (f j) → allow l p.val q.val i.val j.val = true)
    (hD : ∀ i j : Fin 12, i < j → D.Adj i j → (value m.val).testBit (i.val*12+j.val) = false) :
    D ⊑ Cᶜ := by
  have h := hvalid p q hp hq m hm
  let label := index n p.val q.val m
  have hi : Function.Injective (label) := by
    intro i j e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact (h i j hij).1 e
    · exact (h j i hji).1 e.symm
  have avoid (i j : Fin 12) (hij : i < j) (hadj : D.Adj i j) :
      ¬ C.Adj (f (label i)) (f (label j)) := by
    intro hC
    have hfalse := (h i j hij).2 (hD i j hij hadj)
    rcases lt_or_gt_of_ne (h i j hij).1 with hp|hp
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_left hv,max_eq_right hv,hallow _ _ hp hC] at hfalse
      contradiction
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_right hv,max_eq_left hv,hallow _ _ hp hC.symm] at hfalse
      contradiction
  refine ⟨⟨⟨f ∘ label,?_⟩,f.injective.comp hi⟩⟩
  intro i j hij
  apply (compl_adj C _ _).mpr
  refine ⟨fun h => hij.ne (hi (f.injective h)),?_⟩
  rcases lt_or_gt_of_ne hij.ne with h|h
  · exact avoid i j h hij
  · exact fun he => avoid j i h hij.symm he.symm

theorem place {D : SimpleGraph (Fin 12)} {m : Fin 4}
    (cert : ∀ {u : Layout}, u ∈ allLayouts → ∃ n, Valid u n) (hm : 2 ≤ m.val)
    (ht : C.CliqueFree 3) (hS : S.card = 9) (hind : C.IsIndepSet (S : Set V))
    (hr : r ∈ L C S) (hs : s ∈ L C S) (hrs : r ≠ s) (P : Pair C S x y)
    (hD : ∀ i j : Fin 12, i < j → D.Adj i j → (value m.val).testBit (i.val*12+j.val) = false) :
    D ⊑ Cᶜ := by
  obtain ⟨x',y',P',hx,hy⟩ := orient ht hS P
  obtain ⟨p,R,a⟩ := flag ht hS P'.e (by omega) (by omega) hr
  obtain ⟨q,W,b⟩ := flag ht hS P'.e (by omega) (by omega) hs
  obtain ⟨l,hl,g,hg,hed,hmem⟩ := ordered (sep ht P'.e) (filter_subset _ _) (filter_subset _ _)
    a.setsub b.setsub hS hx hy a.size b.size
  obtain ⟨hp,hq⟩ := fit a b hmem
  obtain ⟨n,hn⟩ := cert hl
  obtain ⟨z,hz,zr,zs,zx,zy⟩ := outside hr hs hrs P'
  obtain ⟨f,fg,fz⟩ := appendFour g z hg hz
  exact realize hm hn hp hq f (upper ht hind a b g hg hed f fg ((fz 0).trans zr)
    ((fz 1).trans zs) ((fz 2).trans zx) ((fz 3).trans zy)) hD

end TwoLow

open TwoLow in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro m hm C ht hα _ _ hex hno
  obtain ⟨S,hS,hind,hL⟩ := hex
  have hT : T C S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hno S hS hind hL u (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2
  change (L C S).card = 2 at hL
  obtain ⟨x,y,P⟩ := findPair hα hS (by rw [hT,hL]; decide)
  obtain ⟨r,s,hrs,e⟩ := card_eq_two.mp hL
  have hr : r ∈ L C S := by simp [e]
  have hs : s ∈ L C S := by simp [e]
  refine place covered hm ht hS hind hr hs hrs P ?_
  intro i j hij h
  have hz := h.2
  rw [min_eq_left hij.le,max_eq_right hij.le] at hz
  rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl <;> exact hz
