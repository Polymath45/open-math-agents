import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Polymath45
-- H1 := ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23),     let A (S : Finset (Fin 23)) (u : Fin 23) := S.filter (C.Adj u)     let L (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card ≤ 2)     let T (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card = 3)     let I (S : Finset (Fin 23)) := S.card = 9 ∧ C.IsIndepSet (S : Set (Fin 23))     C.CliqueFree 3 → (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →     (∃ S, I S ∧ (L S).card ≥ 3) →     (∀ S, I S → (L S).card ≤ 3 ∧ (2 ≤ (L S).card → (L S).card+(T S).card ≤ 4)) →     (∀ S, I S → ∀ u ∈ S, ((T S).filter (C.Adj u)).card ≤ (if m.val=0 then 2 else 4)) →     (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, x 0 ∈ L S → x 1 ∈ L S → x 2 ∈ L S ∪ T S →       ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ C.Adj (x i) (x j) ∧         (A S (x i) ∩ A S (x k)).Nonempty ∧ (A S (x j) ∩ A S (x k)).Nonempty) →     (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, (∀ i,x i∈T S) → ∀ u∈S,       (∀ i,C.Adj (x i) u) → m.val=1 ∧       ((∀ i, A S (x i)=A S (x 0)) ∨ (∀ i j,i≠j → A S (x i) ∩ A S (x j) = {u}))) →     (∀ S, I S → ∀ x : Fin 4 ↪ Fin 23, (∀ i : Fin 4,i.val<3 → x i∈L S) → x 3∈L S∪T S →       ∀ i : Fin 4, ((univ : Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1) →     (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ


/-!
Three low vertices force a five-cycle through two points of the
independent nine-set. An edge between two larger supports yields
one of size four. We orient the five-cycle so that the first support
meets its first marked point, or the second support contains both
marked points. Two extra labels in the nine-set give the low supports
room to have two members each. These constraints bound all possible
edges on the fourteen labels used below.

The finite placement certificates use twelve base-16 digits. For a
size-four support mask u, the digit at i is the image of target label i.
Each Batch packs sixteen placements. Only the 91 masks satisfying Good
for each of the two targets require placements. All tests are checked
by Lean's kernel.
-/
open Finset SimpleGraph
open scoped Classical

namespace LowAnchor

def value (m : Nat) : Nat :=
  if m = 0 then 14855280693082744087392632874 else 4951760378943817067685560330

def allowed (u i j : Nat) : Bool :=
  if j == 13 then
    if u.testBit 0 then true else if i < 9 then !u.testBit i else i == 12
  else if j == 12 then
    if i < 9 then u.testBit i
    else if u.testBit 0 then i == 10 && !u.testBit 1 && !u.testBit 3
    else i == 11 || (i == 9 && !u.testBit 2)
  else if j == 11 then i == 0 || i == 1
  else if j == 10 then i == 1 || i == 3 || i == 9
  else if j == 9 then i == 0 || i == 2
  else false

def pop (u : Nat) : Nat := ((List.range 9).filter (fun i => u.testBit i)).length

def label (n : Nat) (i : Fin 12) : Fin 14 :=
  ⟨((n >>> (4*i.val)) % 16) % 14, Nat.mod_lt _ (by decide)⟩

abbrev Good (u : Nat) : Prop :=
  pop u = 4 ∧ (u.testBit 0 = true ∨ u.testBit 1 = false)

abbrev Valid (m u n : Nat) : Prop :=
  ∀ i j : Fin 12, i < j →
    label n i ≠ label n j ∧
    ((value m).testBit (i.val*12+j.val) = false →
      allowed u (min (label n i).val (label n j).val) (max (label n i).val (label n j).val) = false)

abbrev Batch (m start size store : Nat) : Prop :=
  ∀ i ∈ List.range size, Good (start+i) →
    Valid m (start+i) ((store >>> (48*i)) % (2^48))

def Covered (m start size : Nat) : Prop :=
  ∀ i ∈ List.range size, Good (start+i) → ∃ n, Valid m (start+i) n

theorem covered {m start size store} (h : Batch m start size store) : Covered m start size := by
  intro i hi hgood
  exact ⟨_, h i hi hgood⟩

theorem attach {m start a b} (l : Covered m start a) (r : Covered m (start+a) b) :
    Covered m start (a+b) := by
  intro i hi
  have := List.mem_range.mp hi
  by_cases h : i < a
  · exact l i (List.mem_range.mpr h)
  · have hr := r (i-a) (List.mem_range.mpr (by omega))
    rwa [show start+a+(i-a)=start+i by omega] at hr

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_0 : Batch 0 0 16 0x2876543a0c1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_16 : Batch 0 16 16 0x876542b1c3a0000000000000827654b9c3a1000000000000000000000000000000000000837654bac290000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_32 : Batch 0 32 16 0x876452b1c3a0000000000000827645b9c3a1000000000000000000000000000000000000837645bac290000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_48 : Batch 0 48 16 0x3587d46b1a920000000000000000000000008754c69b321a0000000000000000000000000000000000005187634b2c09000000000000287654b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_64 : Batch 0 64 16 0x875462b1c3a0000000000000827546b9c3a1000000000000000000000000000000000000837546bac290000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_80 : Batch 0 80 16 0x3687d45b1a920000000000000000000000008764c59b321a0000000000000000000000000000000000006187534b2c09000000000000287564b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_96 : Batch 0 96 16 0x3687d54b1a920000000000000000000000008765c49b321a0000000000000000000000000000000000006187435b2c09000000000000287465b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_112 : Batch 0 112 16 0x635487bad290000000000000000000000000000000000000625487b9d3a10000000000000000000000006281b7590c43000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_128 : Batch 0 128 16 0x865472b1c3a0000000000000826547b9c3a1000000000000000000000000000000000000836547bac290000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_144 : Batch 0 144 16 0x3786d45b1a920000000000000000000000008674c59b321a0000000000000000000000000000000000007186534b2c09000000000000286574b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_160 : Batch 0 160 16 0x3786d54b1a920000000000000000000000008675c49b321a0000000000000000000000000000000000007186435b2c09000000000000286475b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_176 : Batch 0 176 16 0x735486bad290000000000000000000000000000000000000725486b9d3a10000000000000000000000007281b6590c43000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_192 : Batch 0 192 16 0x3785d64b1a920000000000000000000000008576c49b321a0000000000000000000000000000000000007185436b2c09000000000000285476b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_208 : Batch 0 208 16 0x736485bad290000000000000000000000000000000000000726485b9d3a10000000000000000000000007281b5690c43000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_224 : Batch 0 224 16 0x736584bad290000000000000000000000000000000000000726584b9d3a10000000000000000000000007281b4690c53000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_240 : Batch 0 240 16 0x765482a3d0b1 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_256 : Batch 0 256 16 0x765482b1c3a0000000000000726548b9c3a1000000000000000000000000000000000000736548bac290000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_272 : Batch 0 272 16 0x3876d45b1a920000000000000000000000007684c59b321a0000000000000000000000000000000000008176534b2c09000000000000276584b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_288 : Batch 0 288 16 0x3876d54b1a920000000000000000000000007685c49b321a0000000000000000000000000000000000008176435b2c09000000000000276485b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_304 : Batch 0 304 16 0x835476bad290000000000000000000000000000000000000825476b9d3a10000000000000000000000008271b6590c43000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_320 : Batch 0 320 16 0x3875d64b1a920000000000000000000000007586c49b321a0000000000000000000000000000000000008175436b2c09000000000000275486b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_336 : Batch 0 336 16 0x836475bad290000000000000000000000000000000000000826475b9d3a10000000000000000000000008271b5690c43000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_352 : Batch 0 352 16 0x836574bad290000000000000000000000000000000000000826574b9d3a10000000000000000000000008271b4690c53000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_368 : Batch 0 368 16 0x865472a3d0b1 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_384 : Batch 0 384 16 0x3865d74b1a920000000000000000000000006587c49b321a0000000000000000000000000000000000008165437b2c09000000000000265487b3c9a1000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_400 : Batch 0 400 16 0x837465bad290000000000000000000000000000000000000827465b9d3a10000000000000000000000008261b5790c43000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_416 : Batch 0 416 16 0x837564bad290000000000000000000000000000000000000827564b9d3a10000000000000000000000008261b4790c53000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_432 : Batch 0 432 16 0x875462a3d0b1 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_448 : Batch 0 448 16 0x837654bad290000000000000000000000000000000000000827654b9d3a10000000000000000000000008251b4790c63000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_464 : Batch 0 464 16 0x876452a3d0b1 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_480 : Batch 0 480 16 0x876542a3d0b1 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h0_496 : Batch 0 496 16 0x0 := by decide +kernel

theorem cover0 : Covered 0 0 512 :=
  (@attach 0 0 256 256
  (@attach 0 0 128 128
  (@attach 0 0 64 64
  (@attach 0 0 32 32
  (@attach 0 0 16 16
  (covered h0_0) (covered h0_16)) (@attach 0 32 16 16
  (covered h0_32) (covered h0_48))) (@attach 0 64 32 32
  (@attach 0 64 16 16
  (covered h0_64) (covered h0_80)) (@attach 0 96 16 16
  (covered h0_96) (covered h0_112)))) (@attach 0 128 64 64
  (@attach 0 128 32 32
  (@attach 0 128 16 16
  (covered h0_128) (covered h0_144)) (@attach 0 160 16 16
  (covered h0_160) (covered h0_176))) (@attach 0 192 32 32
  (@attach 0 192 16 16
  (covered h0_192) (covered h0_208)) (@attach 0 224 16 16
  (covered h0_224) (covered h0_240))))) (@attach 0 256 128 128
  (@attach 0 256 64 64
  (@attach 0 256 32 32
  (@attach 0 256 16 16
  (covered h0_256) (covered h0_272)) (@attach 0 288 16 16
  (covered h0_288) (covered h0_304))) (@attach 0 320 32 32
  (@attach 0 320 16 16
  (covered h0_320) (covered h0_336)) (@attach 0 352 16 16
  (covered h0_352) (covered h0_368)))) (@attach 0 384 64 64
  (@attach 0 384 32 32
  (@attach 0 384 16 16
  (covered h0_384) (covered h0_400)) (@attach 0 416 16 16
  (covered h0_416) (covered h0_432))) (@attach 0 448 32 32
  (@attach 0 448 16 16
  (covered h0_448) (covered h0_464)) (@attach 0 480 16 16
  (covered h0_480) (covered h0_496))))))

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_0 : Batch 1 0 16 0x8726543a0c1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_16 : Batch 1 16 16 0x84276a1b3c050000000000008746529c3a1b000000000000000000000000000000000000874653ac290b000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_32 : Batch 1 32 16 0x85276a1b3c040000000000008756429c3a1b000000000000000000000000000000000000875643ac290b000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_48 : Batch 1 48 16 0x5873a4921d6b000000000000000000000000872654c9b3a10000000000000000000000000000000000008547631b2c090000000000008547623c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_64 : Batch 1 64 16 0x86275a1b3c040000000000008765429c3a1b000000000000000000000000000000000000876543ac290b000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_80 : Batch 1 80 16 0x6873a4921d5b000000000000000000000000872564c9b3a10000000000000000000000000000000000008647531b2c090000000000008647523c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_96 : Batch 1 96 16 0x6873a5921d4b000000000000000000000000872465c9b3a10000000000000000000000000000000000008657431b2c090000000000008657423c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_112 : Batch 1 112 16 0x687543a92d0b0000000000000000000000000000000000006875429a3d1b0000000000000000000000008651b7430c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_128 : Batch 1 128 16 0x87265a1b3c040000000000008675429c3a1b000000000000000000000000000000000000867543ac290b000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_144 : Batch 1 144 16 0x7863a4921d5b000000000000000000000000862574c9b3a10000000000000000000000000000000000008746531b2c090000000000008746523c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_160 : Batch 1 160 16 0x7863a5921d4b000000000000000000000000862475c9b3a10000000000000000000000000000000000008756431b2c090000000000008756423c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_176 : Batch 1 176 16 0x786543a92d0b0000000000000000000000000000000000007865429a3d1b0000000000000000000000008751b6430c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_192 : Batch 1 192 16 0x7853a6921d4b000000000000000000000000852476c9b3a10000000000000000000000000000000000008765431b2c090000000000008765423c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_208 : Batch 1 208 16 0x785643a92d0b0000000000000000000000000000000000007856429a3d1b0000000000000000000000008761b5430c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_224 : Batch 1 224 16 0x784653a92d0b0000000000000000000000000000000000007846529a3d1b0000000000000000000000008761b4530c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_240 : Batch 1 240 16 0x7826543a0d1b := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_256 : Batch 1 256 16 0x78265a1b3c040000000000007685429c3a1b000000000000000000000000000000000000768543ac290b000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_272 : Batch 1 272 16 0x8763a4921d5b000000000000000000000000762584c9b3a10000000000000000000000000000000000007846531b2c090000000000007846523c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_288 : Batch 1 288 16 0x8763a5921d4b000000000000000000000000762485c9b3a10000000000000000000000000000000000007856431b2c090000000000007856423c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_304 : Batch 1 304 16 0x876543a92d0b0000000000000000000000000000000000008765429a3d1b0000000000000000000000007851b6430c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_320 : Batch 1 320 16 0x8753a6921d4b000000000000000000000000752486c9b3a10000000000000000000000000000000000007865431b2c090000000000007865423c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_336 : Batch 1 336 16 0x875643a92d0b0000000000000000000000000000000000008756429a3d1b0000000000000000000000007861b5430c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_352 : Batch 1 352 16 0x874653a92d0b0000000000000000000000000000000000008746529a3d1b0000000000000000000000007861b4530c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_368 : Batch 1 368 16 0x8726543a0d1b := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_384 : Batch 1 384 16 0x8653a7921d4b000000000000000000000000652487c9b3a10000000000000000000000000000000000006875431b2c090000000000006875423c9a1b000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_400 : Batch 1 400 16 0x865743a92d0b0000000000000000000000000000000000008657429a3d1b0000000000000000000000006871b5430c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_416 : Batch 1 416 16 0x864753a92d0b0000000000000000000000000000000000008647529a3d1b0000000000000000000000006871b4530c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_432 : Batch 1 432 16 0x8627543a0d1b := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_448 : Batch 1 448 16 0x854763a92d0b0000000000000000000000000000000000008547629a3d1b0000000000000000000000005871b4630c29000000000000 := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_464 : Batch 1 464 16 0x8527643a0d1b := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_480 : Batch 1 480 16 0x8427653a0d1b := by decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem h1_496 : Batch 1 496 16 0x0 := by decide +kernel

theorem cover1 : Covered 1 0 512 :=
  (@attach 1 0 256 256
  (@attach 1 0 128 128
  (@attach 1 0 64 64
  (@attach 1 0 32 32
  (@attach 1 0 16 16
  (covered h1_0) (covered h1_16)) (@attach 1 32 16 16
  (covered h1_32) (covered h1_48))) (@attach 1 64 32 32
  (@attach 1 64 16 16
  (covered h1_64) (covered h1_80)) (@attach 1 96 16 16
  (covered h1_96) (covered h1_112)))) (@attach 1 128 64 64
  (@attach 1 128 32 32
  (@attach 1 128 16 16
  (covered h1_128) (covered h1_144)) (@attach 1 160 16 16
  (covered h1_160) (covered h1_176))) (@attach 1 192 32 32
  (@attach 1 192 16 16
  (covered h1_192) (covered h1_208)) (@attach 1 224 16 16
  (covered h1_224) (covered h1_240))))) (@attach 1 256 128 128
  (@attach 1 256 64 64
  (@attach 1 256 32 32
  (@attach 1 256 16 16
  (covered h1_256) (covered h1_272)) (@attach 1 288 16 16
  (covered h1_288) (covered h1_304))) (@attach 1 320 32 32
  (@attach 1 320 16 16
  (covered h1_320) (covered h1_336)) (@attach 1 352 16 16
  (covered h1_352) (covered h1_368)))) (@attach 1 384 64 64
  (@attach 1 384 32 32
  (@attach 1 384 16 16
  (covered h1_384) (covered h1_400)) (@attach 1 416 16 16
  (covered h1_416) (covered h1_432))) (@attach 1 448 32 32
  (@attach 1 448 16 16
  (covered h1_448) (covered h1_464)) (@attach 1 480 16 16
  (covered h1_480) (covered h1_496))))))


abbrev V := Fin 23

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

theorem apart (ht : C.CliqueFree 3) (hrs : C.Adj r s) (ha : a ∈ A C S r) : a ∉ A C S s :=
  disjoint_left.mp (sep ht hrs) ha

theorem pair_cover {P : Finset V} (hP : P.card ≤ 2) (ha : a ∈ P) (hb : b ∈ P)
    (hne : a ≠ b) : P ⊆ {a,b} := by
  have hsub : ({a,b} : Finset V) ⊆ P := insert_subset ha (singleton_subset_iff.mpr hb)
  exact (eq_of_subset_of_card_le hsub (by rwa [card_pair hne])).symm.subset

structure Low (C : SimpleGraph V) (S : Finset V) (r s t a b : V) : Prop where
  hr : r ∈ L C S
  hs : s ∈ L C S
  ht : t ∈ L C S
  rt : r ≠ t
  st : s ≠ t
  e : C.Adj r s
  ra : a ∈ A C S r
  sb : b ∈ A C S s
  ta : a ∈ A C S t
  tb : b ∈ A C S t

theorem Low.flip (p : Low C S r s t a b) : Low C S s r t b a :=
  ⟨p.hs,p.hr,p.ht,p.st,p.rt,p.e.symm,p.sb,p.ra,p.tb,p.ta⟩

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

def Oriented (C : SimpleGraph V) (S : Finset V) (x y a b : V) : Prop :=
  Pair C S x y ∧ (A C S x).card = 4 ∧ (a ∈ A C S x ∨ b ∈ A C S x ∨
    (a ∉ A C S x ∧ b ∉ A C S x ∧ a ∈ A C S y ∧ b ∈ A C S y))

theorem align (ht : C.CliqueFree 3) (hS : S.card = 9)
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (q : Pair C S x y) :
    ∃ u v, Oriented C S u v a b := by
  have hsub (u v : V) : A C S u ∪ A C S v ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have aux (u v : V) (h : Pair C S u v) (hu : (A C S u).card = 4) :
      ∃ x y, Oriented C S x y a b := by
    by_cases ha' : a ∈ A C S u
    · exact ⟨u,v,h,hu,.inl ha'⟩
    by_cases hb' : b ∈ A C S u
    · exact ⟨u,v,h,hu,.inr (.inl hb')⟩
    have hcard := card_union_of_disjoint (sep (S:=S) ht h.e)
    by_cases hv : (A C S v).card = 4
    · have hm : a ∈ A C S v ∨ b ∈ A C S v := by
        by_contra hmiss
        have hd : Disjoint ({a,b} : Finset V) (A C S u ∪ A C S v) := by
          refine disjoint_left.mpr ?_
          intro i hi hi'
          rcases mem_insert.mp hi with rfl|hi
          · exact (mem_union.mp hi').elim ha' (fun hz => hmiss (.inl hz))
          · obtain rfl := mem_singleton.mp hi
            exact (mem_union.mp hi').elim hb' (fun hz => hmiss (.inr hz))
        have hbound := card_le_card (union_subset
          (insert_subset ha (singleton_subset_iff.mpr hb)) (hsub u v))
        rw [card_union_of_disjoint hd,card_pair hne,hcard,hu,hv,hS] at hbound
        exact (by decide : ¬ 2 + (4+4) ≤ 9) hbound
      exact ⟨v,u,h.flip,hv,hm.imp_right Or.inl⟩
    · have heq : A C S u ∪ A C S v = S := by
        have hh := h.hy
        exact eq_of_subset_of_card_le (hsub u v) (by omega)
      rw [← heq] at ha hb
      exact ⟨u,v,h,hu,.inr (.inr ⟨ha',hb',(mem_union.mp ha).resolve_left ha',
        (mem_union.mp hb).resolve_left hb'⟩)⟩
  have hbound := card_le_card (hsub x y)
  rw [card_union_of_disjoint (sep ht q.e), hS] at hbound
  have h₁ := q.hx
  have h₂ := q.hy
  by_cases h : (A C S x).card = 4
  · exact aux x y q h
  · exact aux y x q.flip (by omega)

def Contacts (C : SimpleGraph V) (S : Finset V) (s x y a b : V) : Prop :=
  a ∈ A C S x ∨ (a ∉ A C S x ∧ b ∉ A C S x ∧ a ∈ A C S y ∧ b ∈ A C S y ∧ ¬ C.Adj x s)

theorem arrange (ht : C.CliqueFree 3) (hS : S.card = 9)
    (p : Low C S r s t a b) (q : Pair C S x y) :
    ∃ r s a b x y, Low C S r s t a b ∧ Pair C S x y ∧
      (A C S x).card = 4 ∧ Contacts C S s x y a b := by
  have hab : a ≠ b := fun h => apart ht p.e p.ra (h.symm ▸ p.sb)
  obtain ⟨u,v,Q,hu,h⟩ := align ht hS (mem_filter.mp p.ra).1 (mem_filter.mp p.sb).1 hab q
  rcases h with h|h|⟨h₁,h₂,h₃,h₄⟩
  · exact ⟨r,s,a,b,u,v,p,Q,hu,.inl h⟩
  · exact ⟨s,r,b,a,u,v,p.flip,Q,hu,.inl h⟩
  · by_cases e : C.Adj u s
    · exact ⟨s,r,b,a,u,v,p.flip,Q,hu,.inr ⟨h₂,h₁,h₄,h₃,fun e' => tri ht e' e p.e⟩⟩
    · exact ⟨r,s,a,b,u,v,p,Q,hu,.inr ⟨h₁,h₂,h₃,h₄,e⟩⟩

theorem pad (ht : C.CliqueFree 3) (hS : S.card = 9)
    (hr : r ∈ L C S) (ha : a ∈ A C S r) (hx : (A C S x).card = 4)
    (F : Finset V) (hF : F.card ≤ 2) (hd : Disjoint (A C S r) F) :
    ∃ c, c ∈ S ∧ a ≠ c ∧ c ∉ F ∧ A C S r ⊆ {a,c} ∧ (C.Adj x r → c ∉ A C S x) := by
  have h₂ : (A C S r).card ≤ 2 := (mem_filter.mp hr).2
  by_cases h : ∃ c ∈ A C S r, a ≠ c
  · obtain ⟨c,hc,hac⟩ := h
    exact ⟨c,(mem_filter.mp hc).1,hac,disjoint_left.mp hd hc,pair_cover h₂ ha hc hac,
      fun e => apart ht e.symm hc⟩
  · have hsmall : (A C S x ∪ (A C S r ∪ F)).card < S.card := by
      have := card_union_le (A C S x) (A C S r ∪ F)
      have := card_union_le (A C S r) F
      omega
    obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have hac : a ≠ c := fun e => hn (mem_union_right _ (mem_union_left _ (e ▸ ha)))
    refine ⟨c,hc,hac,fun h' => hn (mem_union_right _ (mem_union_right _ h')),?_,
      fun _ h' => hn (mem_union_left _ h')⟩
    intro i hi
    have he : a = i := Classical.byContradiction fun hn' => h ⟨i,hi,hn'⟩
    exact mem_insert.mpr (.inl he.symm)

theorem labelSet (hS : S.card = 9) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ g : Fin 9 ↪ V, univ.map g = S ∧ g 0 = a ∧ g 1 = b ∧ g 2 = c ∧ g 3 = d := by
  let e : Fin 9 ≃ ↥S := Fintype.equivOfCardEq (by simp [hS])
  let z : Fin 4 → ↥S := ![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩]
  have hz : Function.Injective z := by
    intro i j h
    have hv := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;>
      simp [z,hab,hac,had,hbc,hbd,hcd,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm] at hv ⊢
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin 4 => e (i.castAdd 5)) z
    (e.injective.comp (Fin.castAdd_injective 4 5)) hz
  let g : Fin 9 ↪ V := ⟨fun i => (σ (e i)).val,
    Subtype.val_injective.comp (σ.injective.comp e.injective)⟩
  have hmap : univ.map g = S := by
    refine eq_of_subset_of_card_le ?_ (by simp [hS])
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact (σ (e i)).property
  have heq (i : Fin 4) : g (i.castAdd 5) = (z i).val := congrArg Subtype.val (hσ i)
  exact ⟨g,hmap,heq 0,heq 1,heq 2,heq 3⟩

theorem exLabel (p : Low C S r s t a b) (q : Pair C S x y) :
    ∃ h : Fin 5 ↪ V, (∀ i, h i ∉ S) ∧ h 0 = r ∧ h 1 = s ∧ h 2 = t ∧ h 3 = x ∧ h 4 = y := by
  have ne {u v : V} (hu : u ∈ L C S) (hv : 4 ≤ (A C S v).card) : u ≠ v := by
    rintro rfl
    have h₂ : (A C S u).card ≤ 2 := (mem_filter.mp hu).2
    omega
  have outside {u : V} (hu : u ∈ L C S) : u ∉ S := (mem_sdiff.mp (mem_filter.mp hu).1).2
  have hrs := p.e.ne
  have hrt := p.rt
  have hst := p.st
  have hxy := q.e.ne
  have hrx := ne p.hr q.hx
  have hry := ne p.hr q.hy
  have hsx := ne p.hs q.hx
  have hsy := ne p.hs q.hy
  have htx := ne p.ht q.hx
  have hty := ne p.ht q.hy
  let h : Fin 5 → V := ![r,s,t,x,y]
  have hi : Function.Injective h := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp [h,hrs,hrt,hst,hxy,hrx,hry,hsx,hsy,htx,hty,
        hrs.symm,hrt.symm,hst.symm,hxy.symm,hrx.symm,hry.symm,hsx.symm,hsy.symm,htx.symm,hty.symm] at e ⊢
  refine ⟨⟨h,hi⟩,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact outside p.hr
  · exact outside p.hs
  · exact outside p.ht
  · exact q.nx
  · exact q.ny

-- The concatenation uses the Fin.addCases construction from packed_app_left,
-- due to @kumagi in https://github.com/lefttosolve2/open-math-agents/pull/366712.
theorem appendFive (g : Fin 9 ↪ V) (h : Fin 5 ↪ V)
    (hg : univ.map g = S) (hh : ∀ i, h i ∉ S) :
    ∃ f : Fin 14 ↪ V, (∀ i, f (Fin.castAdd 5 i) = g i) ∧
      (∀ j, f (Fin.natAdd 9 j) = h j) := by
  have ne (i : Fin 9) (j : Fin 5) : g i ≠ h j := by
    intro e
    apply hh j
    rw [← hg]
    exact mem_map.mpr ⟨i,mem_univ _,e⟩
  let f : Fin 14 → V := fun i => Fin.addCases (m:=9) (n:=5) (motive:=fun _ => V) g h i
  have hl (i : Fin 9) : f (i.castAdd 5) = g i := Fin.addCases_left _
  have hr (i : Fin 5) : f (Fin.natAdd 9 i) = h i := Fin.addCases_right _
  refine ⟨⟨f,?_⟩,hl,hr⟩
  intro i j e
  cases i using Fin.addCases (m:=9) (n:=5) <;> cases j using Fin.addCases (m:=9) (n:=5)
  · rw [hl,hl] at e
    exact congrArg (Fin.castAdd 5) (g.injective e)
  · rw [hl,hr] at e
    exact (ne _ _ e).elim
  · rw [hr,hl] at e
    exact (ne _ _ e.symm).elim
  · rw [hr,hr] at e
    exact congrArg (Fin.natAdd 9) (h.injective e)

theorem encode (U : Finset (Fin 9)) :
    ∃ u : ℕ, u < 512 ∧ ∀ i : Fin 9, u.testBit i.val = true ↔ i ∈ U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by decide,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨u,hu,H⟩ := ih
    refine ⟨2^i.val ||| u, Nat.or_lt_two_pow (n := 9) (Nat.pow_lt_pow_right (by decide) i.isLt) hu,?_⟩
    intro j
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      H,mem_insert,Fin.val_inj]
    rw [eq_comm]

-- Counting via List.finRange follows packed_support_count by @kumagi
-- in https://github.com/lefttosolve2/open-math-agents/pull/366712.
theorem mask (g : Fin 9 ↪ V) (hg : univ.map g = S) (hx : (A C S x).card = 4) :
    ∃ u : ℕ, u < 512 ∧ pop u = 4 ∧
      ∀ i : Fin 9, u.testBit i.val = true ↔ g i ∈ A C S x := by
  let U := univ.filter (fun i : Fin 9 => g i ∈ A C S x)
  obtain ⟨u,hu,H⟩ := encode U
  have hm : U.map g = A C S x := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hi).2
    · intro hv
      have hs : v ∈ univ.map g := hg.symm ▸ (mem_filter.mp hv).1
      obtain ⟨i,_,rfl⟩ := mem_map.mp hs
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  refine ⟨u,hu,?_,?_⟩
  · have hn := (List.nodup_finRange 9).filter (fun i => u.testBit i.val)
    have he : ((List.finRange 9).filter (fun i => u.testBit i.val)).toFinset = U := by
      ext i
      simp [H]
    unfold pop
    rw [show List.range 9 = (List.finRange 9).map Fin.val from by decide,
      List.filter_map,List.length_map]
    change ((List.finRange 9).filter (fun i => u.testBit i.val)).length = 4
    rw [← List.toFinset_card_of_nodup hn,he,← card_map (f:=g),hm,hx]
  · intro i
    rw [H]
    simp [U]

theorem indices {f : Fin 14 ↪ V} {i j k : Fin 14} {u v : V}
    (hj : f j = u) (hk : f k = v) (hi : f i ∈ ({u,v} : Finset V)) : i = j ∨ i = k := by
  rcases mem_insert.mp hi with h|h
  · exact .inl (f.injective (h.trans hj.symm))
  · exact .inr (f.injective ((mem_singleton.mp h).trans hk.symm))

set_option maxHeartbeats 1200000 in
theorem upper {u : ℕ} (ht : C.CliqueFree 3) (hind : C.IsIndepSet (S : Set V))
    (p : Low C S r s t a b) (q : Pair C S x y) (h : Contacts C S s x y a b)
    (hra : A C S r ⊆ {a,c}) (hsb : A C S s ⊆ {b,d})
    (hrc : C.Adj x r → c ∉ A C S x) (hsd : C.Adj x s → d ∉ A C S x)
    (g : Fin 9 ↪ V) (hg : univ.map g = S)
    (ga : g 0 = a) (gb : g 1 = b) (gc : g 2 = c) (gd : g 3 = d)
    (f : Fin 14 ↪ V) (fg : ∀ i, f (Fin.castAdd 5 i) = g i)
    (fr : f 9 = r) (fs : f 10 = s) (ft : f 11 = t) (fx : f 12 = x) (fy : f 13 = y)
    (he : ∀ i : Fin 9, u.testBit i.val = true ↔ g i ∈ A C S x) :
    ∀ i j : Fin 14, i < j → C.Adj (f i) (f j) → allowed u i.val j.val = true := by
  have pull (i : Fin 14) (hi : i.val < 9) : g ⟨i.val,hi⟩ = f i := (fg ⟨i.val,hi⟩).symm
  have member (i : Fin 14) (hi : i.val < 9) : f i ∈ S := by
    rw [← hg]
    exact mem_map.mpr ⟨_,mem_univ _,pull i hi⟩
  have hit (i : Fin 14) (hi : i.val < 9) : u.testBit i.val = true ↔ f i ∈ A C S x := by
    rw [← pull i hi]
    exact he ⟨i.val,hi⟩
  have fa : f 0 = a := (fg 0).trans ga
  have fb : f 1 = b := (fg 1).trans gb
  have fc : f 2 = c := (fg 2).trans gc
  have fd : f 3 = d := (fg 3).trans gd
  have bit₀ : u.testBit 0 = true ↔ a ∈ A C S x := by
    rw [← ga]
    exact he 0
  have bit₁ : u.testBit 1 = true ↔ b ∈ A C S x := by
    rw [← gb]
    exact he 1
  have bit₂ : u.testBit 2 = true ↔ c ∈ A C S x := by
    rw [← gc]
    exact he 2
  have bit₃ : u.testBit 3 = true ↔ d ∈ A C S x := by
    rw [← gd]
    exact he 3
  have no : ¬ C.Adj t r := fun e => apart ht e p.ta p.ra
  have no' : ¬ C.Adj t s := fun e => apart ht e p.tb p.sb
  have hab : a ≠ b := fun heq => apart ht p.e p.ra (heq.symm ▸ p.sb)
  have htab := pair_cover (show (A C S t).card ≤ 2 from (mem_filter.mp p.ht).2) p.ta p.tb hab
  intro i j hij e
  rcases (show j.val < 9 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 by omega) with
    hj|rfl|rfl|rfl|rfl|rfl
  · exact (hind (member i (by omega)) (member j hj) e.ne e).elim
  · rw [fr] at e
    rcases indices fa fc (hra (mem_filter.mpr ⟨member i (by omega),e.symm⟩)) with rfl|rfl <;> rfl
  · rw [fs] at e
    by_cases h₉ : i = 9
    · subst i
      rfl
    rcases indices fb fd (hsb (mem_filter.mpr ⟨member i (by omega),e.symm⟩)) with rfl|rfl <;> rfl
  · rw [ft] at e
    rcases (show i.val < 9 ∨ i = 9 ∨ i = 10 by omega) with hi|rfl|rfl
    · rcases indices fa fb (htab (mem_filter.mpr ⟨member i hi,e.symm⟩)) with rfl|rfl <;> rfl
    · rw [fr] at e
      exact (no e.symm).elim
    · rw [fs] at e
      exact (no' e.symm).elim
  · rw [fx] at e
    rcases (show i.val < 9 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with hi|rfl|rfl|rfl
    · have hh := (hit i hi).mpr (mem_filter.mpr ⟨member i hi,e.symm⟩)
      simp [allowed,hi,hh]
    · rw [fr] at e
      have h₀ := Bool.eq_false_iff.mpr (mt bit₀.mp (apart ht e p.ra))
      have h₂ := Bool.eq_false_iff.mpr (mt bit₂.mp (hrc e.symm))
      simp [allowed,h₀,h₂]
    · rw [fs] at e
      rcases h with h|h
      · have h₀ := bit₀.mpr h
        have h₁ := Bool.eq_false_iff.mpr (mt bit₁.mp (apart ht e p.sb))
        have h₃ := Bool.eq_false_iff.mpr (mt bit₃.mp (hsd e.symm))
        simp [allowed,h₀,h₁,h₃]
      · exact (h.2.2.2.2 e.symm).elim
    · rw [ft] at e
      have h₀ := Bool.eq_false_iff.mpr (mt bit₀.mp (apart ht e p.ta))
      simp [allowed,h₀]
  · rw [fy] at e
    rcases h with h|⟨h₀,_,hya,hyb,_⟩
    · simp [allowed,bit₀.mpr h]
    have hfalse := Bool.eq_false_iff.mpr (mt bit₀.mp h₀)
    rcases (show i.val < 9 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with hi|rfl|rfl|rfl|rfl
    · have hh : f i ∈ A C S y := mem_filter.mpr ⟨member i hi,e.symm⟩
      have hbit := Bool.eq_false_iff.mpr (mt (hit i hi).mp (apart ht q.e.symm hh))
      simp [allowed,hi,hfalse,hbit]
    · rw [fr] at e
      exact (apart ht e p.ra hya).elim
    · rw [fs] at e
      exact (apart ht e p.sb hyb).elim
    · rw [ft] at e
      exact (apart ht e p.ta hya).elim
    · simp [allowed,hfalse]

theorem realize {D : SimpleGraph (Fin 12)} {m u : ℕ} (hm : m < 2) (hu : u < 512)
    (hgood : Good u) (f : Fin 14 ↪ V)
    (hallow : ∀ i j : Fin 14, i < j → C.Adj (f i) (f j) → allowed u i.val j.val = true)
    (hD : ∀ i j : Fin 12, i < j → D.Adj i j → (value m).testBit (i.val*12+j.val) = false) :
    D ⊑ Cᶜ := by
  have cover : Covered m 0 512 := by
    rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
    · exact cover0
    · exact cover1
  have hvalid := cover u (List.mem_range.mpr hu)
  rw [Nat.zero_add] at hvalid
  obtain ⟨n,h⟩ := hvalid hgood
  have hi : Function.Injective (label n) := by
    intro i j e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact (h i j hij).1 e
    · exact (h j i hji).1 e.symm
  have avoid (i j : Fin 12) (hij : i < j) (hadj : D.Adj i j) :
      ¬ C.Adj (f (label n i)) (f (label n j)) := by
    intro hC
    have hfalse := (h i j hij).2 (hD i j hij hadj)
    rcases lt_or_gt_of_ne (h i j hij).1 with hp|hp
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_left hv,max_eq_right hv,hallow _ _ hp hC] at hfalse
      contradiction
    · have hv := Fin.le_def.mp hp.le
      rw [min_eq_right hv,max_eq_left hv,hallow _ _ hp hC.symm] at hfalse
      contradiction
  refine ⟨⟨⟨f ∘ label n,?_⟩,f.injective.comp hi⟩⟩
  intro i j hij
  apply (compl_adj C _ _).mpr
  refine ⟨fun h => hij.ne (hi (f.injective h)),?_⟩
  rcases lt_or_gt_of_ne hij.ne with h|h
  · exact avoid i j h hij
  · exact fun he => avoid j i h hij.symm he.symm

set_option maxHeartbeats 1200000 in
theorem place {D : SimpleGraph (Fin 12)} {m : ℕ} (hm : m < 2)
    (ht : C.CliqueFree 3) (hS : S.card = 9) (hind : C.IsIndepSet (S : Set V))
    (p : Low C S r s t a b) (q : Pair C S x y)
    (hD : ∀ i j : Fin 12, i < j → D.Adj i j → (value m).testBit (i.val*12+j.val) = false) :
    D ⊑ Cᶜ := by
  obtain ⟨r',s',a',b',x',y',p',q',hx,hcon⟩ := arrange ht hS p q
  have hab : a' ≠ b' := fun e => apart ht p'.e p'.ra (e.symm ▸ p'.sb)
  have has : a' ∉ A C S s' := apart ht p'.e p'.ra
  obtain ⟨c,hc,hac,hcs,hr,hrc⟩ := pad ht hS p'.hr p'.ra hx (A C S s')
    (mem_filter.mp p'.hs).2 (sep ht p'.e)
  have hdis : Disjoint (A C S s') ({a',c} : Finset V) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    rcases mem_insert.mp hi' with rfl|he
    · exact has hi
    · exact hcs (mem_singleton.mp he ▸ hi)
  obtain ⟨d,hd,hbd,hd',hs,hsd⟩ := pad ht hS p'.hs p'.sb hx {a',c}
    ((card_pair hac).le) hdis
  have hbc : b' ≠ c := fun e => hcs (e ▸ p'.sb)
  have had : a' ≠ d := fun e => hd' (mem_insert.mpr (.inl e.symm))
  have hcd : c ≠ d := fun e => hd' (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
  obtain ⟨g,hg,ga,gb,gc,gd⟩ := labelSet hS (mem_filter.mp p'.ra).1 (mem_filter.mp p'.sb).1
    hc hd hab hac had hbc hbd hcd
  obtain ⟨z,hz,zr,zs,zt,zx,zy⟩ := exLabel p' q'
  obtain ⟨f,fg,fz⟩ := appendFive g z hg hz
  obtain ⟨u,hu,hpop,he⟩ := mask g hg hx
  have hg₀ : u.testBit 0 = true ↔ a' ∈ A C S x' := by
    rw [← ga]
    exact he 0
  have hg₁ : u.testBit 1 = true ↔ b' ∈ A C S x' := by
    rw [← gb]
    exact he 1
  have hg' : Good u := by
    refine ⟨hpop,?_⟩
    rcases hcon with h|h
    · exact .inl (hg₀.mpr h)
    · exact .inr (Bool.eq_false_iff.mpr (mt hg₁.mp h.2.1))
  exact realize hm hu hg' f (upper ht hind p' q' hcon hr hs hrc hsd g hg ga gb gc gd f fg
    ((fz 0).trans zr) ((fz 1).trans zs) ((fz 2).trans zt) ((fz 3).trans zx) ((fz 4).trans zy) he) hD

end LowAnchor

open LowAnchor in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hm C A' L' T' I ht hα hex hbound _ hmix _ _
  obtain ⟨S,hI,hL⟩ := hex
  obtain ⟨hsmall,hall⟩ := hbound S hI
  have hcard : (L' S).card = 3 := by omega
  let e : Fin 3 ≃ ↥(L' S) := Fintype.equivOfCardEq (by simp [hcard])
  let z : Fin 3 ↪ Fin 23 := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have hz (i : Fin 3) : z i ∈ L' S := (e i).property
  obtain ⟨i,j,k,hij,hik,hjk,hij',⟨a,ha⟩,⟨b,hb⟩⟩ :=
    hmix S hI z (hz 0) (hz 1) (mem_union_left _ (hz 2))
  have p : Low C S (z i) (z j) (z k) a b :=
    ⟨hz i,hz j,hz k,z.injective.ne hik,z.injective.ne hjk,hij',
      (mem_inter.mp ha).1,(mem_inter.mp hb).1,(mem_inter.mp ha).2,(mem_inter.mp hb).2⟩
  obtain ⟨x,y,q⟩ := findPair hα hI.1 (hall (by omega))
  refine place hm ht hI.1 hI.2 p q ?_
  intro i j hij h
  have hz' := h.2
  rw [min_eq_left hij.le,max_eq_right hij.le] at hz'
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> exact hz'
