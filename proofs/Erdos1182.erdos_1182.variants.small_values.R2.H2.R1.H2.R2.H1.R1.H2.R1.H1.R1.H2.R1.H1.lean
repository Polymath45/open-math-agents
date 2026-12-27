import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

-- Prior proof on main
-- Credit: @MonMothma1ABY
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c672bb5b474fc99f0823f3c6cd24909629a1b72f/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368303
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Polymath45
-- H1 := ∀ n : ℕ, 12 ≤ n → n ≤ 13 → ∀ Q : SimpleGraph (Fin n),   Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →   (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →   ∀ f : Fin 18 → Fin n, Function.Surjective f →   (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →   let P := Q.comap f   let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card   Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →   (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →   (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →   (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →   (∀ i,1≤w i ∧ w i≤2) → (∑ i:Fin n,w i)=18 →   (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) →   (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6) →   (∀ v,P.degree v=4→     let S:=P.neighborFinset v     let X:=univ\insert v S     6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card) →   False

/-!
The map onto twelve or thirteen quotient classes has fibers of size at
most two. With twelve classes one fiber must be doubled. Separate one
of its elements to obtain a thirteenth singleton class. After permuting
the classes, the first five are doubled and the remaining eight are
singletons. The triangle and weighted independence bounds survive
this refinement.

For this first order-ten mask, choose labels maximizing a binary
adjacency string among all permutations preserving the two weights.
Every leaf of the certificate checks a triangle, a heavy independent
set, a heavy neighborhood, an improving permutation, or a ten-label
placement. The placement lifts along the fiber equivalences.

The checker and the fiber argument adapt the local proofs for
Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3
and Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.
The mask, search certificate and refinement here are specific to the
present twelve- or thirteen-class target.
-/

namespace FirstTemplate

abbrev W := Fin 18
variable {n : Nat}

def w (i : Fin n) : Nat := if i.val < 18 - n then 2 else 1
def b (hn : 10 ≤ n) (x : W) : Fin n :=
  ⟨if x.val < 2 * (18 - n) then x.val / 2 else x.val - (18 - n), by split <;> omega⟩

def required (i j : Fin 10) : Bool :=
  !(618970019714747783169716278 : Nat).testBit (i.val * 10 + j.val)

def index (a b : (Fin n)) : Nat := 13 * a.val + b.val

def addPair (s : Nat) (a b : (Fin n)) := (s ||| 2 ^ index a b) ||| 2 ^ index b a

abbrev Pair (n : Nat) := (Fin n) × (Fin n)

def improves (s t : Nat) (p : (Fin n) → (Fin n)) : List (Pair n) → Bool
  | [] => false
  | (i,j) :: l =>
    let add := s.testBit (index (p i) (p j))
    let del := t.testBit (index i j)
    (add && del) || ((add || del || decide ((p i = i ∧ p j = j) ∨ (p i = j ∧ p j = i))) && improves s t p l)

def tally : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k+1, r => r 0 + tally k (fun i => r i.succ)

-- The hexadecimal digits encode a permutation and its inverse.
def digits (hn : 10 ≤ n) (m : Nat) (i : Fin n) : Fin n :=
  ⟨m / 16 ^ i.val % 16 % n, Nat.mod_lt _ (by omega)⟩

def absent (t : Nat) (i j : Fin n) := i = j ∨ t.testBit (index i j) = true
instance (t : Nat) (i j : Fin n) : Decidable (absent t i j) := by unfold absent; infer_instance

def unpack (hn : 10 ≤ n) (k m : Nat) (i : Fin k) : Fin n :=
  ⟨m / 16 ^ i.val % 16 % n, Nat.mod_lt _ (by omega)⟩

def path (m : Nat) (i : Fin 10) : W := ⟨m / 18 ^ i.val % 18, Nat.mod_lt _ (by decide)⟩

inductive Tree (n : Nat) where
  | B (a b : Fin n) (yes no : Tree n)
  | T (a b c : Fin n)
  | G (k u : Nat)
  | S (a : Fin n) (k u : Nat)
  | P (m r : Nat)
  | H (u : Nat)

def check (hn : 10 ≤ n) (order : List (Pair n)) (s t : Nat) : Tree n → Bool
  | .B i j l r => check hn order (addPair s i j) t l && check hn order s (addPair t i j) r
  | .T i j k => s.testBit (index i j) && s.testBit (index i k) && s.testBit (index j k)
  | .G k u =>
    let p := unpack hn k u
    decide ((7 ≤ tally k (fun i => w (p i))) ∧
      ∀ i j, i ≠ j → p i ≠ p j ∧ t.testBit (index (p i) (p j)) = true)
  | .S a k u =>
    let p := unpack hn k u
    decide ((7 ≤ tally k (fun i => w (p i))) ∧ (∀ i, s.testBit (index a (p i)) = true) ∧
      ∀ i j, i < j → p i ≠ p j)
  | .P m r => decide (∀ i, digits hn r (digits hn m i) = i ∧ w (digits hn m i) = w i) &&
      improves s t (digits hn m) order
  | .H u =>
    let p := path u
    decide (∀ i j, i < j → p i ≠ p j ∧
      (required i j = true → absent t (b hn (p i)) (b hn (p j))))

def order13 : List (Pair 13) := [
  (0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),
  (2,4),(3,4),(2,5),(1,5),(3,5),(4,5),(0,5),(2,6),
  (1,6),(3,6),(4,6),(0,6),(2,7),(1,7),(3,7),(4,7),
  (0,7),(2,8),(1,8),(3,8),(4,8),(0,8),(2,9),(1,9),
  (3,9),(4,9),(0,9),(2,10),(1,10),(3,10),(4,10),(0,10),
  (2,11),(1,11),(3,11),(4,11),(0,11),(2,12),(1,12),(3,12),
  (4,12),(0,12),(5,6),(5,7),(6,7),(5,8),(6,8),(7,8),
  (5,9),(6,9),(7,9),(8,9),(5,10),(6,10),(7,10),(8,10),
  (9,10),(5,11),(6,11),(7,11),(8,11),(9,11),(10,11),(5,12),
  (6,12),(7,12),(8,12),(9,12),(10,12),(11,12)]

def Valid (s t : Nat) : Prop := ∃ c : Tree 13, check (by decide) order13 s t c = true

theorem joinCase {s t : Nat} (i j : Fin 13)
    (l : Valid (addPair s i j) t) (r : Valid s (addPair t i j)) : Valid s t := by
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := r
  exact ⟨.B i j a b, Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩

-- Shared labels for repeated subtrees and leaves.
def z0 := Tree.B (n:=13) 6 10
def z1 := Tree.B (n:=13) 6 9
def z2 := Tree.B (n:=13) 8 9
def z3 := Tree.B (n:=13) 5 10
def z4 := Tree.B (n:=13) 5 9
def z5 := Tree.B (n:=13) 7 9
def z6 := Tree.B (n:=13) 7 8
def z7 := Tree.B (n:=13) 6 8
def z8 := Tree.B (n:=13) 7 10
def z9 := Tree.B (n:=13) 5 8
def z10 := Tree.B (n:=13) 8 10
def z11 := Tree.B (n:=13) 9 10
def z12 := Tree.B (n:=13) 4 10
def z13 := Tree.P (n:=13) 0xcba8976543210 0xcba8976543210
def z14 := Tree.P (n:=13) 0xcb9a876543210 0xcb9a876543210
def z15 := Tree.B (n:=13) 1 10
def z16 := Tree.B (n:=13) 4 11
def z17 := Tree.B (n:=13) 2 10
def z18 := Tree.B (n:=13) 6 7
def z19 := Tree.B (n:=13) 4 9
def z20 := Tree.B (n:=13) 1 11
def z21 := Tree.B (n:=13) 2 11
def z22 := Tree.B (n:=13) 3 10
def z23 := Tree.G (n:=13) 5 0xa6530
def z24 := Tree.B (n:=13) 2 9
def z25 := Tree.B (n:=13) 1 9
def z26 := Tree.B (n:=13) 5 7
def z27 := Tree.B (n:=13) 6 11
def z28 := Tree.B (n:=13) 5 6
def z29 := Tree.B (n:=13) 0 10
def z30 := Tree.P (n:=13) 0xcba9786543210 0xcba9786543210
def z31 := Tree.B (n:=13) 5 11
def z32 := Tree.B (n:=13) 3 11
def z33 := Tree.B (n:=13) 3 9
def z34 := Tree.B (n:=13) 4 8
def z35 := Tree.G (n:=13) 5 0x96530
def z36 := Tree.T (n:=13) 6 7 9
def z37 := Tree.P (n:=13) 0xcb98a76543210 0xcb8a976543210
def z38 := Tree.B (n:=13) 0 9
def z39 := Tree.T (n:=13) 6 7 10
def z40 := Tree.P (n:=13) 0xcba8796543210 0xcba7986543210
def z41 := Tree.G (n:=13) 4 0xa421
def z42 := Tree.G (n:=13) 4 0xb421
def z43 := Tree.B (n:=13) 0 11
def z44 := Tree.B (n:=13) 1 8
def z45 := Tree.T (n:=13) 6 8 10
def z46 := Tree.T (n:=13) 6 8 9
def z47 := Tree.P (n:=13) 0xcba9875643210 0xcba9875643210
def z48 := Tree.T (n:=13) 2 5 6
def z49 := Tree.B (n:=13) 3 8
def z50 := Tree.B (n:=13) 2 8
def z51 := Tree.P (n:=13) 0xcb987a6543210 0xcb7a986543210
def z52 := Tree.G (n:=13) 4 0x9421
def z53 := Tree.B (n:=13) 7 11
def z54 := Tree.G (n:=13) 5 0xa6540
def z55 := Tree.G (n:=13) 5 0x98721
def z56 := Tree.P (n:=13) 0xca98b76543210 0xc8ba976543210
def z57 := Tree.B (n:=13) 0 8
def z58 := Tree.B (n:=13) 4 12
def z59 := Tree.B (n:=13) 4 7
def z60 := Tree.T (n:=13) 4 8 9
def z61 := Tree.T (n:=13) 5 8 9
def z62 := Tree.B (n:=13) 1 12
def z63 := Tree.T (n:=13) 3 7 8
def z64 := Tree.S (n:=13) 2 5 0xa6540
def z65 := Tree.P (n:=13) 0xca987b6543210 0xc7ba986543210
def z66 := Tree.T (n:=13) 6 9 10
def z67 := Tree.P (n:=13) 0xcba9768543210 0xcba9687543210
def z68 := Tree.S (n:=13) 4 7 0xba98765
def z69 := Tree.G (n:=13) 5 0xb6530
def z70 := Tree.T (n:=13) 5 7 9
def z71 := Tree.B (n:=13) 2 12
def z72 := Tree.B (n:=13) 3 12
def z73 := Tree.P (n:=13) 0xcba8769543210 0xcba6987543210
def z74 := Tree.P (n:=13) 0xcba9867543210 0xcba9867543210
def z75 := Tree.T (n:=13) 0 8 9
def z76 := Tree.P (n:=13) 0xcab9876543210 0xcab9876543210
def z77 := Tree.G (n:=13) 5 0x96540
def z78 := Tree.P (n:=13) 0xca9b876543210 0xc9ba876543210
def z79 := Tree.G (n:=13) 5 0x86540
def z80 := Tree.T (n:=13) 6 7 8
def z81 := Tree.B (n:=13) 1 7
def z82 := Tree.B (n:=13) 3 7
def z83 := Tree.S (n:=13) 5 5 0x98721
def z84 := Tree.G (n:=13) 4 0x8421
def z85 := Tree.S (n:=13) 2 5 0xb6540
def z86 := Tree.S (n:=13) 5 5 0xa8721
def z87 := Tree.B (n:=13) 8 11
def z88 := Tree.G (n:=13) 4 0xa430
def z89 := Tree.S (n:=13) 2 5 0x96540
def z90 := Tree.T (n:=13) 5 9 10
def z91 := Tree.G (n:=13) 5 0x98530
def z92 := Tree.P (n:=13) 0xcb9876a543210 0xcb6a987543210
def z93 := Tree.G (n:=13) 5 0x86530
def z94 := Tree.T (n:=13) 5 7 8
def z95 := Tree.T (n:=13) 0 9 10
def z96 := Tree.B (n:=13) 2 7
def z97 := Tree.B (n:=13) 9 11
def z98 := Tree.G (n:=13) 5 0xb6540
def z99 := Tree.S (n:=13) 5 5 0xa9821
def z100 := Tree.G (n:=13) 4 0x9430
def z101 := Tree.B (n:=13) 0 7
def z102 := Tree.T (n:=13) 7 8 10
def z103 := Tree.G (n:=13) 5 0xa7530
def z104 := Tree.T (n:=13) 4 7 8
def z105 := Tree.G (n:=13) 4 0xb430
def z106 := Tree.G (n:=13) 5 0x76540
def z107 := Tree.G (n:=13) 4 0x8430
def z108 := Tree.B (n:=13) 0 12
def z109 := Tree.G (n:=13) 5 0xa9530
def z110 := Tree.T (n:=13) 4 9 10
def z111 := Tree.T (n:=13) 5 7 10
def z112 := Tree.T (n:=13) 0 7 9
def z113 := Tree.T (n:=13) 5 8 10
def z114 := Tree.S (n:=13) 5 5 0xa9721
def z115 := Tree.T (n:=13) 6 7 11
def z116 := Tree.G (n:=13) 5 0x97530
def z117 := Tree.S (n:=13) 2 6 0xb87650
def z118 := Tree.G (n:=13) 5 0xa8721
def z119 := Tree.T (n:=13) 1 5 7
def z120 := Tree.T (n:=13) 7 8 9
def z121 := Tree.G (n:=13) 4 0x9321
def z122 := Tree.G (n:=13) 5 0x76530
def z123 := Tree.B (n:=13) 4 6
def z124 := Tree.G (n:=13) 4 0xa321
def z125 := Tree.P (n:=13) 0xba98c76543210 0x8cba976543210
def z126 := Tree.T (n:=13) 0 7 8
def z127 := Tree.H (n:=13) 3131957544812
def z128 := Tree.P (n:=13) 0xcba9867534120 0xcba9867534120
def z129 := Tree.G (n:=13) 5 0x87621
def z130 := Tree.P (n:=13) 0xca9876b543210 0xc6ba987543210
def z131 := Tree.G (n:=13) 4 0xc421
def z132 := Tree.S (n:=13) 2 6 0xa87650
def z133 := Tree.T (n:=13) 1 5 6
def z134 := Tree.G (n:=13) 4 0x7421
def z135 := Tree.G (n:=13) 5 0xa9821
def z136 := Tree.G (n:=13) 4 0x8321
def z137 := Tree.B (n:=13) 10 11
def z138 := Tree.S (n:=13) 5 5 0xb8721
def z139 := Tree.G (n:=13) 5 0xa9641
def z140 := Tree.B (n:=13) 3 6
def z141 := Tree.S (n:=13) 5 5 0xba921
def z142 := Tree.S (n:=13) 0 5 0xba921
def z143 := Tree.G (n:=13) 4 0xb321
def z144 := Tree.P (n:=13) 0xba987c6543210 0x7cba986543210
def z145 := Tree.S (n:=13) 1 5 0xa7530
def z146 := Tree.G (n:=13) 5 0x98641
def z147 := Tree.T (n:=13) 3 6 7
def z148 := Tree.S (n:=13) 1 5 0xb7530
def z149 := Tree.G (n:=13) 4 0x7430
def z150 := Tree.T (n:=13) 3 6 8
def z151 := Tree.S (n:=13) 2 5 0xc6540
def z152 := Tree.S (n:=13) 1 5 0xb6530
def z153 := Tree.S (n:=13) 1 5 0xa6530
def z154 := Tree.G (n:=13) 5 0x87530
def z155 := Tree.T (n:=13) 7 9 10
def z156 := Tree.T (n:=13) 4 7 9
def z157 := Tree.S (n:=13) 2 5 0x86540
def z158 := Tree.T (n:=13) 8 9 10
def z159 := Tree.G (n:=13) 5 0xa9721
def z160 := Tree.S (n:=13) 0 5 0xa9821
def z161 := Tree.T (n:=13) 5 6 8
def z162 := Tree.P (n:=13) 0xcba9785601234 0xcba9785601234
def z163 := Tree.G (n:=13) 4 0x7321
def z164 := Tree.S (n:=13) 2 6 0x987650
def z165 := Tree.G (n:=13) 4 0x9432
def z166 := Tree.S (n:=13) 5 5 0xb9821
def z167 := Tree.P (n:=13) 0xcba9785634120 0xcba9785634120
def z168 := Tree.G (n:=13) 4 0xc430
def z169 := Tree.T (n:=13) 0 2 8
def z170 := Tree.P (n:=13) 0xcba9865743210 0xcba9857643210
def z171 := Tree.S (n:=13) 0 5 0x98721
def z172 := Tree.P (n:=13) 0xcba9875634120 0xcba9875634120
def z173 := Tree.T (n:=13) 4 8 10
def z174 := Tree.G (n:=13) 4 0x8432
def z175 := Tree.S (n:=13) 1 5 0x96530
def z176 := Tree.G (n:=13) 5 0xa8530
def z177 := Tree.T (n:=13) 6 9 11
def z178 := Tree.G (n:=13) 5 0x87640
def z179 := Tree.H (n:=13) 2922544281644
def z180 := Tree.G (n:=13) 5 0xa8641
def z181 := Tree.P (n:=13) 0xba9876c543210 0x6cba987543210
def z182 := Tree.S (n:=13) 5 5 0x97621
def z183 := Tree.T (n:=13) 0 2 7
def z184 := Tree.T (n:=13) 1 3 9
def z185 := Tree.S (n:=13) 2 6 0xc87650
def z186 := Tree.T (n:=13) 1 3 8
def z187 := Tree.G (n:=13) 5 0xb7530
def z188 := Tree.S (n:=13) 6 5 0xa9732
def z189 := Tree.T (n:=13) 0 2 6
def z190 := Tree.S (n:=13) 6 5 0xba921
def z191 := Tree.S (n:=13) 5 5 0xba821
def z192 := Tree.T (n:=13) 0 8 10
def z193 := Tree.G (n:=13) 5 0x97540
def z194 := Tree.T (n:=13) 6 8 11
def z195 := Tree.H (n:=13) 204882870752
def z196 := Tree.T (n:=13) 7 8 11
def z197 := Tree.G (n:=13) 5 0x98732
def z198 := Tree.G (n:=13) 5 0x87540
def z199 := Tree.G (n:=13) 5 0xa7540
def z200 := Tree.T (n:=13) 5 6 9
def z201 := Tree.T (n:=13) 2 5 8
def z202 := Tree.P (n:=13) 0xba9c876543210 0x9cba876543210
def z203 := Tree.T (n:=13) 2 6 7
def z204 := Tree.T (n:=13) 2 5 7
def z205 := Tree.T (n:=13) 5 6 7
def z206 := Tree.T (n:=13) 1 3 7
def z207 := Tree.S (n:=13) 5 5 0xb9721
def z208 := Tree.P (n:=13) 0xcba9658742301 0xcba9658742301
def z209 := Tree.S (n:=13) 6 5 0xba732
def z210 := Tree.G (n:=13) 5 0x97641
def z211 := Tree.P (n:=13) 0xcb9876a534120 0xcb6a987534120
def z212 := Tree.G (n:=13) 4 0x7432
def z213 := Tree.S (n:=13) 1 5 0x97530
def z214 := Tree.T (n:=13) 3 4 8
def z215 := Tree.S (n:=13) 3 5 0xb8741
def z216 := Tree.G (n:=13) 5 0xa9732
def z217 := Tree.P (n:=13) 0xcba8769534120 0xcba6987534120
def z218 := Tree.S (n:=13) 5 5 0x87621
def z219 := Tree.G (n:=13) 4 0x6430
def z220 := Tree.H (n:=13) 3295938445134
def z221 := Tree.H (n:=13) 204881179182
def z222 := Tree.P (n:=13) 0xcba8967534120 0xcba8967534120
def z223 := Tree.S (n:=13) 6 5 0xba932
def z224 := Tree.H (n:=13) 2923772673890
def z225 := Tree.G (n:=13) 5 0x97621
def z226 := Tree.T (n:=13) 4 5 10
def z227 := Tree.P (n:=13) 0xcba9765843210 0xcba9587643210
def z228 := Tree.G (n:=13) 4 0x6421
def z229 := Tree.H (n:=13) 204884760644
def z230 := Tree.T (n:=13) 0 7 10
def z231 := Tree.T (n:=13) 0 10 11
def z232 := Tree.S (n:=13) 1 5 0xc7530
def z233 := Tree.H (n:=13) 204911413566
def z234 := Tree.H (n:=13) 204911413242
def z235 := Tree.T (n:=13) 3 4 9
def z236 := Tree.P (n:=13) 0xcba9768534120 0xcba9687534120
def z237 := Tree.S (n:=13) 5 5 0xa8621
def z238 := Tree.T (n:=13) 1 7 8
def z239 := Tree.T (n:=13) 3 5 7
def z240 := Tree.T (n:=13) 0 1 9
def z241 := Tree.S (n:=13) 4 7 0xcba9875
def z242 := Tree.G (n:=13) 4 0xc321
def z243 := Tree.T (n:=13) 2 6 8
def z244 := Tree.T (n:=13) 2 7 8
def z245 := Tree.S (n:=13) 1 5 0xc6530
def z246 := Tree.P (n:=13) 0xcba9786534120 0xcba9786534120
def z247 := Tree.G (n:=13) 5 0x98630
def z248 := Tree.S (n:=13) 6 5 0xa8732
def z249 := Tree.H (n:=13) 2923764722610
def z250 := Tree.G (n:=13) 5 0xa7621
def z251 := Tree.S (n:=13) 3 5 0xa8741
def z252 := Tree.T (n:=13) 7 9 11
def z253 := Tree.H (n:=13) 3130737093152
def z254 := Tree.H (n:=13) 3130673045478
def z255 := Tree.G (n:=13) 5 0xa7641
def z256 := Tree.S (n:=13) 5 5 0xa7621
def z257 := Tree.T (n:=13) 0 1 7
def z258 := Tree.T (n:=13) 0 1 8
def z259 := Tree.T (n:=13) 3 4 7
def z260 := Tree.S (n:=13) 0 5 0xa8721
def z261 := Tree.P (n:=13) 0xcba9785643210 0xcba9785643210
def z262 := Tree.S (n:=13) 6 5 0xba821
def z263 := Tree.S (n:=13) 0 5 0xa9721
def z264 := Tree.S (n:=13) 5 5 0xba721
def z265 := Tree.H (n:=13) 2921323829984
def z266 := Tree.P (n:=13) 0xcb9a785601234 0xcb9a785601234
def z267 := Tree.S (n:=13) 6 5 0xb9732
def z268 := Tree.P (n:=13) 0xca9876b534120 0xc6ba987534120
def z269 := Tree.S (n:=13) 5 5 0x98621
def z270 := Tree.P (n:=13) 0xcba8759634120 0xcba6985734120
def z271 := Tree.T (n:=13) 3 5 9
def z272 := Tree.T (n:=13) 3 6 9
def z273 := Tree.T (n:=13) 4 5 11
def z274 := Tree.S (n:=13) 4 7 0xcba9865
def z275 := Tree.S (n:=13) 4 7 0xcba9876
def z276 := Tree.S (n:=13) 2 6 0xb87653
def z277 := Tree.G (n:=13) 4 0x6321
def z278 := Tree.T (n:=13) 0 2 5
def z279 := Tree.S (n:=13) 1 5 0x86530
def z280 := Tree.S (n:=13) 3 5 0xb8641
def z281 := Tree.G (n:=13) 5 0xa9640
def z282 := Tree.G (n:=13) 5 0xba641
def z283 := Tree.G (n:=13) 5 0x87641
def z284 := Tree.P (n:=13) 0xba9876c534120 0x6cba987534120
def z285 := Tree.P (n:=13) 0xcba9875642301 0xcba9875642301
def z286 := Tree.G (n:=13) 5 0x98621
def z287 := Tree.T (n:=13) 3 4 10
def z288 := Tree.H (n:=13) 3097579151526
def z289 := Tree.H (n:=13) 2921259782310
def z290 := Tree.T (n:=13) 4 5 9
def z291 := Tree.T (n:=13) 4 9 11
def z292 := Tree.P (n:=13) 0xcba8765943210 0xcba5987643210
def z293 := Tree.S (n:=13) 1 5 0xa8730
def z294 := Tree.T (n:=13) 1 3 6
def z295 := Tree.T (n:=13) 0 1 6
def z296 := Tree.G (n:=13) 5 0xa9630
def z297 := Tree.T (n:=13) 5 8 11
def z298 := Tree.G (n:=13) 5 0xa8540
def z299 := Tree.P (n:=13) 0xcb9a875643210 0xcb9a875643210
def z300 := Tree.G (n:=13) 5 0x98640
def z301 := Tree.P (n:=13) 0xcba9876534120 0xcba9876534120
def z302 := Tree.P (n:=13) 0xcba8975601234 0xcba8975601234
def z303 := Tree.T (n:=13) 3 8 9
def z304 := Tree.H (n:=13) 3130639036170
def z305 := Tree.H (n:=13) 204986994666
def z306 := Tree.S (n:=13) 4 6 0xba9872
def z307 := Tree.S (n:=13) 4 6 0xca9872
def z308 := Tree.T (n:=13) 3 5 8
def z309 := Tree.G (n:=13) 4 0x6432
def z310 := Tree.T (n:=13) 0 1 5
def z311 := Tree.S (n:=13) 1 5 0x98730
def z312 := Tree.S (n:=13) 1 5 0xb8730
def z313 := Tree.S (n:=13) 0 5 0xb8721
def z314 := Tree.S (n:=13) 7 5 0xba930
def z315 := Tree.S (n:=13) 6 5 0xa9721
def z316 := Tree.H (n:=13) 3097579154766
def z317 := Tree.T (n:=13) 8 9 11
def z318 := Tree.S (n:=13) 6 5 0xa9821
def z319 := Tree.S (n:=13) 0 5 0xba721
def z320 := Tree.S (n:=13) 0 5 0xb9821
def z321 := Tree.S (n:=13) 3 5 0xa8641
def z322 := Tree.T (n:=13) 5 9 11
def z323 := Tree.S (n:=13) 0 5 0xcba21
def z324 := Tree.H (n:=13) 3331537276146
def z325 := Tree.P (n:=13) 0xcb987a5601234 0xcb7a985601234
def z326 := Tree.H (n:=13) 3133151924834
def z327 := Tree.H (n:=13) 2899389922278
def z328 := Tree.H (n:=13) 3130635059396
def z329 := Tree.P (n:=13) 0xcba9658713042 0xcba9658713042
def z330 := Tree.T (n:=13) 5 6 10
def z331 := Tree.H (n:=13) 2899219861158
def z332 := Tree.P (n:=13) 0xcba9865734120 0xcba9857634120
def z333 := Tree.T (n:=13) 3 5 6
def z334 := Tree.S (n:=13) 2 6 0xa87653
def z335 := Tree.S (n:=13) 2 5 0x76540
def z336 := Tree.G (n:=13) 4 0x5430
def z337 := Tree.H (n:=13) 3097575177992
def z338 := Tree.G (n:=13) 5 0xa8640
def z339 := Tree.T (n:=13) 5 7 11
def z340 := Tree.H (n:=13) 3133185937058
def z341 := Tree.H (n:=13) 3120971596460
def z342 := Tree.H (n:=13) 3340150356320
def z343 := Tree.H (n:=13) 3133185940298
def z344 := Tree.G (n:=13) 5 0xa7640
def z345 := Tree.H (n:=13) 3131931485488
def z346 := Tree.S (n:=13) 3 5 0xc8641
def z347 := Tree.G (n:=13) 5 0xc6540
def z348 := Tree.S (n:=13) 0 5 0xba821
def z349 := Tree.S (n:=13) 6 5 0xa9832
def z350 := Tree.S (n:=13) 6 5 0x98732
def z351 := Tree.P (n:=13) 0xbac9876543210 0xacb9876543210
def z352 := Tree.S (n:=13) 4 5 0xb9832
def z353 := Tree.H (n:=13) 3133177985778
def z354 := Tree.G (n:=13) 5 0x98730
def z355 := Tree.P (n:=13) 0xcba9875601234 0xcba9875601234
def z356 := Tree.P (n:=13) 0xca987b5601234 0xc7ba985601234
def z357 := Tree.H (n:=13) 3122131964258
def z358 := Tree.H (n:=13) 2502497307212
def z359 := Tree.H (n:=13) 204986796992
def z360 := Tree.H (n:=13) 2921293794534
def z361 := Tree.H (n:=13) 204880980860
def z362 := Tree.H (n:=13) 2911498261744
def z363 := Tree.S (n:=13) 0 5 0x87621
def z364 := Tree.H (n:=13) 2713131018476
def z365 := Tree.P (n:=13) 0xcba9758634120 0xcba9685734120
def z366 := Tree.P (n:=13) 0xcb9875a634120 0xcb6a985734120
def z367 := Tree.G (n:=13) 5 0x97541
def z368 := Tree.T (n:=13) 3 6 10
def z369 := Tree.T (n:=13) 3 7 9
def z370 := Tree.T (n:=13) 4 8 11
def z371 := Tree.T (n:=13) 1 3 10
def z372 := Tree.G (n:=13) 4 0xa432
def z373 := Tree.T (n:=13) 3 4 11
def z374 := Tree.G (n:=13) 4 0x9420
def z375 := Tree.S (n:=13) 3 6 0xba9870
def z376 := Tree.P (n:=13) 0xcba9876543120 0xcba9876543120
def z377 := Tree.P (n:=13) 0xcba9876542310 0xcba9876542310
def z378 := Tree.S (n:=13) 1 5 0x87530
def z379 := Tree.P (n:=13) 0xcb98765a43210 0xcb5a987643210
def z380 := Tree.S (n:=13) 3 5 0xc8741
def z381 := Tree.P (n:=13) 0xcb98a75643210 0xcb8a975643210
def z382 := Tree.H (n:=13) 2922552234544
def z383 := Tree.H (n:=13) 204884958318
def z384 := Tree.G (n:=13) 5 0x97640
def z385 := Tree.G (n:=13) 5 0x87630
def z386 := Tree.T (n:=13) 6 10 11
def z387 := Tree.P (n:=13) 0xcb98a67534120 0xcb8a967534120
def z388 := Tree.G (n:=13) 5 0xa8732
def z389 := Tree.P (n:=13) 0xcba8795601234 0xcba7985601234
def z390 := Tree.H (n:=13) 3130635059072
def z391 := Tree.P (n:=13) 0xcb87a95601234 0xcb87a95601234
def z392 := Tree.H (n:=13) 2700996619686
def z393 := Tree.H (n:=13) 3131897473264
def z394 := Tree.G (n:=13) 5 0x98632
def z395 := Tree.P (n:=13) 0xcba9876542301 0xcba9876542301
def z396 := Tree.T (n:=13) 4 7 10
def z397 := Tree.S (n:=13) 3 6 0xb87651
def z398 := Tree.S (n:=13) 1 5 0xa8530
def z399 := Tree.S (n:=13) 1 5 0xba930
def z400 := Tree.S (n:=13) 1 5 0xa9830
def z401 := Tree.T (n:=13) 0 1 10
def z402 := Tree.T (n:=13) 2 4 5
def z403 := Tree.S (n:=13) 1 5 0x96540
def z404 := Tree.S (n:=13) 1 5 0xa6540
def z405 := Tree.P (n:=13) 0xca98765b43210 0xc5ba987643210
def z406 := Tree.T (n:=13) 2 4 6
def z407 := Tree.S (n:=13) 4 5 0xba932
def z408 := Tree.H (n:=13) 3086593206414
def z409 := Tree.S (n:=13) 0 5 0xb9721
def z410 := Tree.S (n:=13) 6 5 0xb9821
def z411 := Tree.P (n:=13) 0xcba8975643210 0xcba8975643210
def z412 := Tree.P (n:=13) 0xcba8796534120 0xcba7986534120
def z413 := Tree.H (n:=13) 3120911524912
def z414 := Tree.H (n:=13) 2911558333292
def z415 := Tree.H (n:=13) 2899215886976
def z416 := Tree.T (n:=13) 7 10 11
def z417 := Tree.H (n:=13) 625574588008
def z418 := Tree.G (n:=13) 5 0xa9730
def z419 := Tree.P (n:=13) 0xca98b67534120 0xc8ba967534120
def z420 := Tree.P (n:=13) 0xba98c67534120 0x8cba967534120
def z421 := Tree.S (n:=13) 4 5 0xa9832
def z422 := Tree.S (n:=13) 4 5 0xa8732
def z423 := Tree.P (n:=13) 0xba987c5601234 0x7cba985601234
def z424 := Tree.H (n:=13) 2923772677130
def z425 := Tree.H (n:=13) 204950894876
def z426 := Tree.G (n:=13) 5 0xa8621
def z427 := Tree.H (n:=13) 3109857552112
def z428 := Tree.H (n:=13) 2921289817760
def z429 := Tree.G (n:=13) 6 0x987650
def z430 := Tree.S (n:=13) 3 6 0xa87651
def z431 := Tree.S (n:=13) 0 5 0xba621
def z432 := Tree.S (n:=13) 0 5 0xa9621
def z433 := Tree.S (n:=13) 4 6 0xa98762
def z434 := Tree.S (n:=13) 4 6 0xb98762
def z435 := Tree.S (n:=13) 1 5 0xb9530
def z436 := Tree.S (n:=13) 1 5 0xb8530
def z437 := Tree.S (n:=13) 1 5 0xb9830
def z438 := Tree.S (n:=13) 3 6 0xcba980
def z439 := Tree.S (n:=13) 3 6 0xa98760
def z440 := Tree.S (n:=13) 3 6 0xba9850
def z441 := Tree.S (n:=13) 3 6 0xa98750
def z442 := Tree.S (n:=13) 1 5 0xb6540
def z443 := Tree.S (n:=13) 2 5 0x96530
def z444 := Tree.S (n:=13) 2 5 0xa6530
def z445 := Tree.S (n:=13) 2 5 0xb6530
def z446 := Tree.P (n:=13) 0xcba9876540123 0xcba9876540123
def z447 := Tree.S (n:=13) 1 5 0x76530
def z448 := Tree.S (n:=13) 3 5 0x98741
def z449 := Tree.S (n:=13) 0 5 0xc8721
def z450 := Tree.P (n:=13) 0xcba9657842301 0xcba9568742301
def z451 := Tree.H (n:=13) 624935517056
def z452 := Tree.H (n:=13) 2922552238108
def z453 := Tree.G (n:=13) 5 0xb9721
def z454 := Tree.G (n:=13) 5 0xb8721
def z455 := Tree.H (n:=13) 624933627812
def z456 := Tree.G (n:=13) 5 0xb8640
def z457 := Tree.H (n:=13) 3295934468360
def z458 := Tree.P (n:=13) 0xca9b875643210 0xc9ba875643210
def z459 := Tree.H (n:=13) 3109959592024
def z460 := Tree.H (n:=13) 3097575177668
def z461 := Tree.H (n:=13) 3319270815280
def z462 := Tree.H (n:=13) 3341370807980
def z463 := Tree.H (n:=13) 624969528956
def z464 := Tree.H (n:=13) 3341310736432
def z465 := Tree.H (n:=13) 3097575177344
def z466 := Tree.S (n:=13) 4 5 0xb9732
def z467 := Tree.T (n:=13) 5 10 11
def z468 := Tree.G (n:=13) 5 0xb8641
def z469 := Tree.S (n:=13) 6 5 0xb8732
def z470 := Tree.S (n:=13) 4 5 0x98732
def z471 := Tree.H (n:=13) 3122199991946
def z472 := Tree.S (n:=13) 0 5 0xcb821
def z473 := Tree.P (n:=13) 0xcba6579813042 0xcba6579813042
def z474 := Tree.G (n:=13) 5 0xb8530
def z475 := Tree.H (n:=13) 2921255808128
def z476 := Tree.H (n:=13) 2921259785226
def z477 := Tree.S (n:=13) 3 5 0xa7641
def z478 := Tree.H (n:=13) 205015338186
def z479 := Tree.H (n:=13) 2922518222320
def z480 := Tree.H (n:=13) 204951092874
def z481 := Tree.H (n:=13) 2911490308844
def z482 := Tree.H (n:=13) 2711910566816
def z483 := Tree.S (n:=13) 1 5 0xc8730
def z484 := Tree.G (n:=13) 5 0xa6541
def z485 := Tree.P (n:=13) 0xcba9786501234 0xcba9786501234
def z486 := Tree.G (n:=13) 5 0xa8730
def z487 := Tree.P (n:=13) 0xcba8796501234 0xcba7986501234
def z488 := Tree.P (n:=13) 0xca9875b634120 0xc6ba985734120
def z489 := Tree.P (n:=13) 0xba9875c634120 0x6cba985734120
def z490 := Tree.P (n:=13) 0xcba9765834120 0xcba9587634120
def z491 := Tree.T (n:=13) 3 5 10
def z492 := Tree.P (n:=13) 0xcab9875643210 0xcab9875643210
def z493 := Tree.S (n:=13) 0 5 0xcb721
def z494 := Tree.S (n:=13) 0 5 0x98621
def z495 := Tree.T (n:=13) 4 6 11
def z496 := Tree.T (n:=13) 4 6 10
def z497 := Tree.T (n:=13) 3 7 10
def z498 := Tree.S (n:=13) 1 5 0xa9530
def z499 := Tree.S (n:=13) 1 5 0x98530
def z500 := Tree.S (n:=13) 2 6 0x987653
def z501 := Tree.G (n:=13) 4 0xa420
def z502 := Tree.G (n:=13) 4 0x8420
def z503 := Tree.S (n:=13) 3 6 0xcba950
def z504 := Tree.S (n:=13) 1 5 0x86540
def z505 := Tree.P (n:=13) 0xcba9876534210 0xcba9876534210
def z506 := Tree.S (n:=13) 2 5 0x86530
def z507 := Tree.H (n:=13) 3120911528476
def z508 := Tree.G (n:=13) 5 0xb9821
def z509 := Tree.P (n:=13) 0xca98b75643210 0xc8ba975643210
def z510 := Tree.H (n:=13) 624999762368
def z511 := Tree.H (n:=13) 204884760320
def z512 := Tree.G (n:=13) 5 0xa8630
def z513 := Tree.H (n:=13) 3122199988706
def z514 := Tree.H (n:=13) 2899219864398
def z515 := Tree.P (n:=13) 0xcb987a6534120 0xcb7a986534120
def z516 := Tree.S (n:=13) 6 5 0xb9721
def z517 := Tree.P (n:=13) 0xcba8976534120 0xcba8976534120
def z518 := Tree.S (n:=13) 4 5 0xc9732
def z519 := Tree.H (n:=13) 3134364412900
def z520 := Tree.P (n:=13) 0xc9ba785601234 0xca9b785601234
def z521 := Tree.H (n:=13) 205013449590
def z522 := Tree.H (n:=13) 3340014310664
def z523 := Tree.S (n:=13) 6 5 0xba832
def z524 := Tree.H (n:=13) 3342557236722
def z525 := Tree.G (n:=13) 5 0xba732
def z526 := Tree.H (n:=13) 625582144984
def z527 := Tree.S (n:=13) 4 5 0xb8732
def z528 := Tree.H (n:=13) 3122131967498
def z529 := Tree.H (n:=13) 3320491254626
def z530 := Tree.S (n:=13) 3 5 0xb9841
def z531 := Tree.H (n:=13) 3284986509330
def z532 := Tree.H (n:=13) 204879092588
def z533 := Tree.H (n:=13) 204879092264
def z534 := Tree.H (n:=13) 3130703080928
def z535 := Tree.G (n:=13) 5 0x98740
def z536 := Tree.H (n:=13) 3120911528152
def z537 := Tree.G (n:=13) 5 0xb7540
def z538 := Tree.H (n:=13) 3111146019146
def z539 := Tree.H (n:=13) 2912786728778
def z540 := Tree.P (n:=13) 0xcba8975642301 0xcba8975642301
def z541 := Tree.H (n:=13) 624351640220
def z542 := Tree.H (n:=13) 2713138971376
def z543 := Tree.P (n:=13) 0xcb986a7534120 0xcb7a968534120
def z544 := Tree.P (n:=13) 0xcba8765942301 0xcba5987642301
def z545 := Tree.P (n:=13) 0xcba9658734120 0xcba9658734120
def z546 := Tree.P (n:=13) 0xcba9765831402 0xcba9587624031
def z547 := Tree.G (n:=13) 5 0x96541
def z548 := Tree.P (n:=13) 0xcba9875620413 0xcba9875620413
def z549 := Tree.P (n:=13) 0xcba7958602143 0xcba8695710324
def z550 := Tree.H (n:=13) 3130639033254
def z551 := Tree.G (n:=13) 5 0x87632
def z552 := Tree.P (n:=13) 0xcba8765934120 0xcba5987634120
def z553 := Tree.S (n:=13) 3 6 0xb98651
def z554 := Tree.S (n:=13) 3 6 0x987651
def z555 := Tree.S (n:=13) 4 6 0xba9862
def z556 := Tree.G (n:=13) 5 0x76521
def z557 := Tree.G (n:=13) 6 0xa87650
def z558 := Tree.G (n:=13) 5 0xba932
def z559 := Tree.G (n:=13) 5 0xa9832
def z560 := Tree.P (n:=13) 0xcba8796542301 0xcba7986542301
def z561 := Tree.P (n:=13) 0xcba9865734210 0xcba9857634210
def z562 := Tree.P (n:=13) 0xca98b76543201 0xc8ba976543201
def z563 := Tree.P (n:=13) 0xcba9867540213 0xcba9867540213
def z564 := Tree.P (n:=13) 0xcba9768540213 0xcba9687540213
def z565 := Tree.P (n:=13) 0xcb9a786543210 0xcb9a786543210
def z566 := Tree.H (n:=13) 2888233916046
def z567 := Tree.P (n:=13) 0xcb87a95634120 0xcb87a95634120
def z568 := Tree.H (n:=13) 3131931489052
def z569 := Tree.P (n:=13) 0xcba7985634120 0xcba8795634120
def z570 := Tree.H (n:=13) 3342599203466
def z571 := Tree.P (n:=13) 0xca97b86534120 0xc8ba796534120
def z572 := Tree.P (n:=13) 0xba97c86534120 0x8cba796534120
def z573 := Tree.P (n:=13) 0xcb9a785634120 0xcb9a785634120
def z574 := Tree.P (n:=13) 0xca987b6534120 0xc7ba986534120
def z575 := Tree.P (n:=13) 0xba987c6534120 0x7cba986534120
def z576 := Tree.H (n:=13) 2888229938624
def z577 := Tree.P (n:=13) 0xcba7958610324 0xcba8695702143
def z578 := Tree.P (n:=13) 0xcba5678913042 0xcba5678913042
def z579 := Tree.H (n:=13) 3341336797700
def z580 := Tree.H (n:=13) 3310751806564
def z581 := Tree.H (n:=13) 3131957546756
def z582 := Tree.H (n:=13) 3343743663844
def z583 := Tree.P (n:=13) 0xcab9867534120 0xcab9867534120
def z584 := Tree.P (n:=13) 0xcb9a867534120 0xcb9a867534120
def z585 := Tree.P (n:=13) 0xcab9785601234 0xcab9785601234
def z586 := Tree.P (n:=13) 0xcba7659831402 0xcba6598724031
def z587 := Tree.H (n:=13) 3108731184224
def z588 := Tree.H (n:=13) 3122124012978
def z589 := Tree.H (n:=13) 3111180028130
def z590 := Tree.H (n:=13) 2912786725538
def z591 := Tree.H (n:=13) 2502497307536
def z592 := Tree.H (n:=13) 2502501283986
def z593 := Tree.H (n:=13) 2502497306888
def z594 := Tree.P (n:=13) 0xcba8659724031 0xcba6958731402
def z595 := Tree.P (n:=13) 0xca965b8742301 0xc7ba659842301
def z596 := Tree.P (n:=13) 0xba965c8742301 0x7cba659842301
def z597 := Tree.H (n:=13) 3130639036494
def z598 := Tree.H (n:=13) 3131931488728
def z599 := Tree.P (n:=13) 0xcb9765a831402 0xcb6a598724031
def z600 := Tree.H (n:=13) 3120903572012
def z601 := Tree.P (n:=13) 0xcba9758624031 0xcba9685731402
def z602 := Tree.P (n:=13) 0xcba8759642301 0xcba6985742301
def z603 := Tree.P (n:=13) 0xcba8759624031 0xcba6985731402
def z604 := Tree.P (n:=13) 0xcb9875a642301 0xcb6a985742301
def z605 := Tree.P (n:=13) 0xcb9875a624031 0xcb6a985731402
def z606 := Tree.P (n:=13) 0xca9875b642301 0xc6ba985742301
def z607 := Tree.P (n:=13) 0xca9875b624031 0xc6ba985731402
def z608 := Tree.P (n:=13) 0xba9875c642301 0x6cba985742301
def z609 := Tree.P (n:=13) 0xba9875c624031 0x6cba985731402
def z610 := Tree.P (n:=13) 0xcb9a875642301 0xcb9a875642301
def z611 := Tree.P (n:=13) 0xcba8697534120 0xcba7968534120
def z612 := Tree.P (n:=13) 0xca986b7534120 0xc7ba968534120
def z613 := Tree.P (n:=13) 0xba986c7534120 0x7cba968534120
def z614 := Tree.P (n:=13) 0xcba9875610324 0xcba9875602143
def z615 := Tree.P (n:=13) 0xcb98765a42301 0xcb5a987642301
def z616 := Tree.P (n:=13) 0xcb98765a31402 0xcb5a987624031
def z617 := Tree.P (n:=13) 0xcb9a658734120 0xcb9a658734120
def z618 := Tree.P (n:=13) 0xcba8765931402 0xcba5987624031
def z619 := Tree.H (n:=13) 3133184677346
def z620 := Tree.H (n:=13) 2700860570790
def z621 := Tree.P (n:=13) 0xcba9857634120 0xcba9865734120
def z622 := Tree.P (n:=13) 0xcb9865a742301 0xcb6a958742301
def z623 := Tree.P (n:=13) 0xca9865b742301 0xc6ba958742301
def z624 := Tree.P (n:=13) 0xba9865c742301 0x6cba958742301
def z625 := Tree.P (n:=13) 0xcba6859742301 0xcba6859742301
def z626 := Tree.H (n:=13) 3130669068704
def z627 := Tree.H (n:=13) 2689976659110
def z628 := Tree.P (n:=13) 0xcba9867501234 0xcba9867501234
def z629 := Tree.H (n:=13) 2711880531366
def z630 := Tree.P (n:=13) 0xcb98a76542301 0xcb8a976542301
def z631 := Tree.P (n:=13) 0xcba9786542301 0xcba9786542301
def z632 := Tree.P (n:=13) 0xcba9875634210 0xcba9875634210
def z633 := Tree.P (n:=13) 0xcb98a76543201 0xcb8a976543201
def z634 := Tree.P (n:=13) 0xcba9857643120 0xcba9865743120
def z635 := Tree.P (n:=13) 0xcba8759643120 0xcba6985743120
def z636 := Tree.P (n:=13) 0xcb9875a643120 0xcb6a985743120
def z637 := Tree.P (n:=13) 0xca9875b643120 0xc6ba985743120
def z638 := Tree.P (n:=13) 0xcba9875643120 0xcba9875643120
def z639 := Tree.P (n:=13) 0xcba9865743120 0xcba9857643120
def z640 := Tree.P (n:=13) 0xcba9765843120 0xcba9587643120
def z641 := Tree.P (n:=13) 0xcba8765943120 0xcba5987643120
def z642 := Tree.P (n:=13) 0xcba9865742310 0xcba9857642310
def z643 := Tree.P (n:=13) 0xcba9875642310 0xcba9875642310
def z644 := Tree.P (n:=13) 0xcba9876542130 0xcba9876541320
def z645 := Tree.P (n:=13) 0xcba9867540123 0xcba9867540123
def z646 := Tree.P (n:=13) 0xcba9768540123 0xcba9687540123
def z647 := Tree.P (n:=13) 0xcba8769540213 0xcba6987540213
def z648 := Tree.P (n:=13) 0xcba8769540123 0xcba6987540123
def z649 := Tree.P (n:=13) 0xcb9876a540213 0xcb6a987540213
def z650 := Tree.P (n:=13) 0xcb9876a540123 0xcb6a987540123
def z651 := Tree.P (n:=13) 0xca9876b540213 0xc6ba987540213
def z652 := Tree.P (n:=13) 0xca9876b540123 0xc6ba987540123
def z653 := Tree.P (n:=13) 0xcba9857640123 0xcba9865740123
def z654 := Tree.P (n:=13) 0xcba9758640123 0xcba9685740123
def z655 := Tree.P (n:=13) 0xcba9568742301 0xcba9657842301
def z656 := Tree.P (n:=13) 0xcb87a96534120 0xcb87a96534120
def z657 := Tree.P (n:=13) 0xcb97a85634120 0xcb8a795634120
def z658 := Tree.P (n:=13) 0xca97b85634120 0xc8ba795634120
def z659 := Tree.P (n:=13) 0xcb97a86534120 0xcb8a796534120
def z660 := Tree.P (n:=13) 0xca9b785601234 0xc9ba785601234
def z661 := Tree.P (n:=13) 0xba9c785601234 0x9cba785601234
def z662 := Tree.P (n:=13) 0xbca9876543210 0xbca9876543210
def z663 := Tree.P (n:=13) 0xcb8765a931402 0xcb65a98724031
def z664 := Tree.P (n:=13) 0xcba9658731402 0xcba9658724031
def z665 := Tree.P (n:=13) 0xcba7985601234 0xcba8795601234
def z666 := Tree.P (n:=13) 0xcb9765a824031 0xcb6a598731402
def z667 := Tree.P (n:=13) 0xcb9865a724031 0xcb6a958731402
def z668 := Tree.P (n:=13) 0xcb965a8742301 0xcb7a659842301
def z669 := Tree.P (n:=13) 0xcba9658724031 0xcba9658731402
def z670 := Tree.P (n:=13) 0xcba7658931402 0xcba5698724031
def z671 := Tree.P (n:=13) 0xcba6589731402 0xcba6759824031
def z672 := Tree.P (n:=13) 0xcb9658a731402 0xcb6a759824031
def z673 := Tree.P (n:=13) 0xcba9857624031 0xcba9865731402
def z674 := Tree.P (n:=13) 0xcba9758642301 0xcba9685742301
def z675 := Tree.P (n:=13) 0xcba9785642301 0xcba9785642301
def z676 := Tree.P (n:=13) 0xcba9687534120 0xcba9768534120
def z677 := Tree.P (n:=13) 0xca9b658734120 0xc9ba658734120
def z678 := Tree.P (n:=13) 0xcba9657834120 0xcba9568734120
def z679 := Tree.P (n:=13) 0xcba9765842301 0xcba9587642301
def z680 := Tree.P (n:=13) 0xcb9765a810324 0xcb6a598702143
def z681 := Tree.P (n:=13) 0xcb9a786501234 0xcb9a786501234
def z682 := Tree.P (n:=13) 0xcba9876501234 0xcba9876501234
def z683 := Tree.P (n:=13) 0xcba9865731402 0xcba9857624031
def z684 := Tree.P (n:=13) 0xcba9865742301 0xcba9857642301
def z685 := Tree.P (n:=13) 0xcba8659742301 0xcba6958742301
def z686 := Tree.P (n:=13) 0xca9765b831402 0xc6ba598724031
def z687 := Tree.P (n:=13) 0xba9765c831402 0x6cba598724031
def z688 := Tree.P (n:=13) 0xcba8695710324 0xcba7958602143
def z689 := Tree.P (n:=13) 0xcba7596820413 0xcba7596820413
def z690 := Tree.P (n:=13) 0xcba8795634120 0xcba7985634120
def z691 := Tree.P (n:=13) 0xcba9875631402 0xcba9875624031
def z692 := Tree.P (n:=13) 0xcba9865710324 0xcba9857602143
def z693 := Tree.P (n:=13) 0xcba9857631402 0xcba9865724031
def z694 := Tree.P (n:=13) 0xcba9765810324 0xcba9587602143
def z695 := Tree.P (n:=13) 0xcba9758631402 0xcba9685724031
def z696 := Tree.P (n:=13) 0xcba8765910324 0xcba5987602143
def z697 := Tree.P (n:=13) 0xcba8759631402 0xcba6985724031
def z698 := Tree.P (n:=13) 0xcb98765a10324 0xcb5a987602143
def z699 := Tree.P (n:=13) 0xcb9875a631402 0xcb6a985724031
def z700 := Tree.P (n:=13) 0xca98765b10324 0xc5ba987602143
def z701 := Tree.P (n:=13) 0xca9875b631402 0xc6ba985724031
def z702 := Tree.P (n:=13) 0xba98765c10324 0x5cba987602143
def z703 := Tree.P (n:=13) 0xba9875c631402 0x6cba985724031
def z704 := Tree.P (n:=13) 0xcba9875624031 0xcba9875631402
def z705 := Tree.P (n:=13) 0xcba9865724031 0xcba9857631402
def z706 := Tree.P (n:=13) 0xcba9765824031 0xcba9587631402
def z707 := Tree.P (n:=13) 0xcba8765924031 0xcba5987631402
def z708 := Tree.P (n:=13) 0xcb98765a24031 0xcb5a987631402
def z709 := Tree.P (n:=13) 0xca98765b24031 0xc5ba987631402
def z710 := Tree.P (n:=13) 0xba98765c24031 0x5cba987631402
def z711 := Tree.P (n:=13) 0xcb98765a34120 0xcb5a987634120
def z712 := Tree.P (n:=13) 0xcb9a875634120 0xcb9a875634120
def z713 := Tree.P (n:=13) 0xcb8a975634120 0xcb98a75634120
def z714 := Tree.P (n:=13) 0xca8b975634120 0xc9b8a75634120
def z715 := Tree.P (n:=13) 0xcba8975634120 0xcba8975634120
def z716 := Tree.P (n:=13) 0xcba6598734120 0xcba7659834120
def z717 := Tree.P (n:=13) 0xcba8976542301 0xcba8976542301
def z718 := Tree.P (n:=13) 0xcba7986542301 0xcba8796542301
def z719 := Tree.P (n:=13) 0xcb97a86542301 0xcb8a796542301
def z720 := Tree.P (n:=13) 0xcba9765834210 0xcba9587634210
def z721 := Tree.P (n:=13) 0xcba9875643201 0xcba9875643201
def z722 := Tree.P (n:=13) 0xcba9865743201 0xcba9857643201
def z723 := Tree.P (n:=13) 0xcba8976543201 0xcba8976543201
def z724 := Tree.P (n:=13) 0xcba9867543201 0xcba9867543201
def z725 := Tree.P (n:=13) 0xcba9768543201 0xcba9687543201
def z726 := Tree.P (n:=13) 0xcba8769543201 0xcba6987543201
def z727 := Tree.P (n:=13) 0xcb9876a543201 0xcb6a987543201
def z728 := Tree.P (n:=13) 0xca9876b543201 0xc6ba987543201

end FirstTemplate

namespace FirstTemplate

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

lemma tally_eq (k : ℕ) (r : Fin k → ℕ) : tally k r = ∑ i, r i := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [tally, Fin.sum_univ_succ, ih]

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
    simpa only [hv,tally_eq] using hc.1
  | S a k code =>
    let p := unpack hl k code
    simp only [check, decide_eq_true_eq] at hc
    let u : Fin k ↪ Fin n := ⟨p, inj p hc.2.2⟩
    refine False.elim (heavy hi (u.trans v) ?_
      (fun i j _ h => ht _ (is3Clique_triple_iff.mpr
        ⟨hs a (p i) (hc.2.1 i), hs a (p j) (hc.2.1 j), h⟩)))
    change 7 ≤ ∑ i, w (v (p i))
    simpa only [hv,tally_eq] using hc.1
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

abbrev V := Fin 13
abbrev b13 : W → V := b (by decide)

def size (g : W → V) (i : V) := (univ.filter fun x => g x = i).card

lemma b_size : ∀ i : V, size b13 i = w i := by decide +kernel

lemma split_twelve (f : W → Fin 12) (hf : Function.Surjective f)
    (hh : ∀ z, (univ.filter fun x => f x = z).card ≤ 2)
    (ht : ∃ z, (univ.filter fun x => f x = z).card = 2) :
    ∃ (g : W → V) (a : V → Fin 12), Function.Surjective g ∧
      (∀ i, size g i ≤ 2) ∧ ∀ x, a (g x) = f x := by
  obtain ⟨z,hz⟩ := ht
  obtain ⟨x,hx⟩ := hf z
  let g (y : W) : V := if y = x then Fin.last 12 else (f y).castSucc
  let a : V → Fin 12 := Fin.lastCases (f x) (fun i => i)
  have ha (y : W) : a (g y) = f y := by
    by_cases hy : y = x
    · subst y
      simp only [g,if_pos rfl,a,Fin.lastCases_last]
    · simp [g,a,hy]
  refine ⟨g,a,?_,?_,ha⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨x, by simp [g]⟩
    · have ex : ∃ y, f y = j ∧ y ≠ x := by
        by_contra h
        obtain ⟨u,hu⟩ := hf j
        have h₁ : ∀ y, f y = j → y = x := by
          intro y hy
          by_contra hne
          exact h ⟨y,hy,hne⟩
        have he : j = z := hu.symm.trans ((congrArg f (h₁ u hu)).trans hx)
        have sub : (univ.filter fun y => f y = z) ⊆ ({x} : Finset W) := by
          intro y hy
          exact mem_singleton.mpr (h₁ y ((mem_filter.mp hy).2.trans he.symm))
        have le := card_le_card sub
        rw [hz,card_singleton] at le
        omega
      obtain ⟨y,hy,hne⟩ := ex
      exact ⟨y, by simp [g,hne,hy]⟩
  · intro i
    apply le_trans _ (hh (a i))
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (ha y).symm.trans (congrArg a (mem_filter.mp hy).2)⟩

def count (p : V → ℕ) (k : ℕ) := (univ.filter fun i => p i = k).card

lemma sizes (g : W → V) (hg : Function.Surjective g) (hh : ∀ i, size g i ≤ 2) :
    ∃ v : V ↪ V, ∀ i, size g (v i) = w i := by
  let p := size g
  have pp (i : V) : 1 ≤ p i ∧ p i ≤ 2 := by
    obtain ⟨x,hx⟩ := hg i
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hh i⟩
  have total : ∑ i, p i = 18 := by
    simpa [size,p] using
      (card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) (by simp)).symm
  have c : count p 1 + count p 2 = 13 := by
    unfold count
    rw [card_filter,card_filter,← sum_add_distrib]
    calc
      _ = ∑ _ : V, (1 : ℕ) := by
        apply sum_congr rfl
        intro i _
        have := pp i
        split_ifs <;> omega
      _ = _ := by simp
  have t : count p 1 + 2*count p 2 = 18 := by
    unfold count
    rw [card_filter,card_filter,mul_sum,← sum_add_distrib,← total]
    apply sum_congr rfl
    intro i _
    have := pp i
    split_ifs <;> omega
  have hv (k : ℕ) : count w k = count p k := by
    have h₁ : count w 1 = 8 := by decide
    have h₂ : count w 2 = 5 := by decide
    by_cases h : k = 1 ∨ k = 2
    · rcases h with rfl | rfl <;> omega
    · unfold count
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and]
      have := pp i
      unfold w
      split_ifs <;> omega
  let e (k : ℕ) : {i : V // w i = k} ≃ {i // p i = k} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact hv k)
  exact ⟨(Equiv.ofFiberEquiv e).toEmbedding,Equiv.ofFiberEquiv_map e⟩

lemma lift_classes (g : W → V) (v : V ↪ V)
    (hv : ∀ i, size g (v i) = w i) : ∃ e : W ≃ W, ∀ x, g (e x) = v (b13 x) := by
  have h (i : V) : size (fun x => v (b13 x)) i = size g i := by
    obtain ⟨j,rfl⟩ := (Finite.injective_iff_bijective.mp v.injective).2 i
    rw [hv,← b_size]
    simp [size]
  let e (i : V) : {x // v (b13 x) = i} ≃ {x // g x = i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact h i)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

lemma exclude (cert : Valid 0 0) {P : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (hP : Maximal (fun D : SimpleGraph W => D.CliqueFree 3) P)
    (hn : ¬∃ f : Fin 10 ↪ W, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ P.Adj (f i) (f j))
    (hp : ∀ A : Finset W, P.IsIndepSet (A : Set W) → A.card ≤ 6)
    (hg : Function.Surjective g) (hs : ∀ i, size g i ≤ 2)
    (he : ∀ x y, G.Adj (g x) (g y) ↔ P.Adj x y) : False := by
  obtain ⟨v,hv⟩ := sizes g hg hs
  obtain ⟨e,he'⟩ := lift_classes g v hv
  let R := G.comap (fun i => v i)
  have hr (x y : W) : R.Adj (b13 x) (b13 y) ↔ P.Adj (e x) (e y) := by
    change G.Adj (v (b13 x)) (v (b13 y)) ↔ _
    simpa only [he'] using he (e x) (e y)
  have ht : R.CliqueFree 3 := by
    intro S hS
    obtain ⟨i,j,k,hij,hik,hjk,_⟩ := is3Clique_iff.mp hS
    obtain ⟨x,hx⟩ := hg (v i)
    obtain ⟨y,hy⟩ := hg (v j)
    obtain ⟨z,hz⟩ := hg (v k)
    apply hP.1 _
    apply is3Clique_triple_iff.mpr
    exact ⟨(he x y).mp (by rw [hx,hy]; exact hij),
      (he x z).mp (by rw [hx,hz]; exact hik), (he y z).mp (by rw [hy,hz]; exact hjk)⟩
  have hi (A : Finset V) (hA : R.IsIndepSet (A : Set V)) : (∑ i ∈ A, w i) ≤ 6 := by
    simp_rw [← b_size]
    unfold size
    rw [sum_card_fiberwise_eq_card_filter]
    rw [← card_map e.toEmbedding]
    apply hp
    intro x hx y hy _ had
    obtain ⟨x,hx0,rfl⟩ := mem_map.mp hx
    obtain ⟨y,hy0,rfl⟩ := mem_map.mp hy
    have h := (hr x y).mpr had
    exact hA (mem_filter.mp hx0).2 (mem_filter.mp hy0).2 h.ne h
  obtain ⟨c,hc⟩ := cert
  obtain ⟨f,hf⟩ := solution (Q:=R) (hl:=by decide) (by decide) ht hi _ c hc
  apply hn
  refine ⟨f.trans e.toEmbedding,?_⟩
  intro i j hij hb had
  exact hf i j hij (by simp [required,hb]) ((hr _ _).mpr had)

theorem from_check (cert : Valid 0 0) : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi Q _ _ f hf hh P ww hP hn hp _ _ _ _ _ _
  obtain ⟨g,a,hg,hs,ha⟩ : ∃ (g : W → V) (a : V → Fin n), Function.Surjective g ∧
      (∀ i, size g i ≤ 2) ∧ ∀ x, a (g x) = f x := by
    rcases (show n = 12 ∨ n = 13 by omega) with rfl | rfl
    · apply split_twelve f hf hh
      by_contra h
      have hsum := (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp))
      have hle : (∑ i, (univ.filter fun x => f x = i).card) ≤ ∑ _ : Fin 12, (1 : ℕ) := by
        apply sum_le_sum
        intro i _
        have ha := hh i
        have hb : (univ.filter fun x => f x = i).card ≠ 2 := fun he => h ⟨i,he⟩
        omega
      rw [← hsum] at hle
      simp at hle
    · exact ⟨f,id,hf,hh,fun _ => rfl⟩
  refine exclude cert (G := Q.comap a) hP hn hp hg hs ?_
  intro x y
  change Q.Adj (a (g x)) (a (g y)) ↔ Q.Adj (f x) (f y)
  rw [ha,ha]

end FirstTemplate

namespace FirstTemplate

def t1 : Tree 13 :=
  (.T 0 1 2)
theorem case1 : Valid 0x800c00a00e 0x0 := ⟨t1, by decide +kernel⟩

def t2 : Tree 13 :=
  (.T 0 1 3)
theorem case2 : Valid 0x1800401200e 0x8008000 := ⟨t2, by decide +kernel⟩

def t3 : Tree 13 :=
  (.T 0 2 3)
theorem case3 : Valid 0x2002802402200e 0x10008018000 := ⟨t3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t4 : Tree 13 :=
  (.B 2 6 (z96 z335 (z81 (z50 z157 (z44 (.S 1 5 0x87540) (z49 (z24 z89 (z25 (.S 1 5 0x97540) (z33 (z17 z64 (z15 (.S 1 5 0xa7540) (z22 (z21 z85 (z20 (.S 1 5
  0xb7540) (z32 (z71 z151 (z62 (.S 1 5 0xc7540) (z72 z438 z242))) z143))) z124))) z121))) z136))) (z82 (z50 z157 (z44 z30 (z49 (z24 z89 (z25 z40 (z33 (z17
  z64 (z15 z51 (z22 (z21 z85 (z20 z65 (z32 z375 z143))) z124))) z121))) z136))) z163))) (.B 1 6 z376 (z140 (z96 z74 (z81 (.P 0xcba9867543120
  0xcba9867543120) (z82 (z50 z67 (z44 (.P 0xcba9768543120 0xcba9687543120) (z49 (z24 z73 (z25 (.P 0xcba8769543120 0xcba6987543120) (z33 (z17 z92 (z15 (.P
  0xcb9876a543120 0xcb6a987543120) (z22 z439 z124))) z121))) z136))) z163))) z277)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case4 : Valid 0xc00600080c406200e 0x30028018000 := ⟨t4, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t5 : Tree 13 :=
  (.B 2 6 (z96 z335 (z81 (z50 z157 (z44 (z24 z89 (z25 (.S 1 5 0x98740) (z33 (z17 z64 (z15 (.S 1 5 0xa8740) (z22 (z21 z85 (z20 (.S 1 5 0xb8740) (z32 (z71
  z151 (z62 (.S 1 5 0xc8740) (z72 z503 z242))) z143))) z124))) z121))) (z49 (z24 z89 (z25 z13 (z33 (z17 z64 (z15 z37 (z22 (z21 z85 (z20 z56 (z32 z440
  z143))) z124))) z121))) z136))) (z82 (z50 z157 (z44 z30 (z49 (z24 z89 (z25 z40 (z33 (z17 z64 (z15 z51 (z22 z441 z124))) z121))) z136))) z163))) (.B 1 6
  (z96 z74 (z81 (z50 z67 (z44 (.S 1 5 0x87640) (z49 (z24 z73 (z25 (.S 1 5 0x97640) (z33 (z17 z92 (z15 (.S 1 5 0xa7640) (z22 (z21 z130 (z20 (.S 1 5 0xb7640)
  (z32 z440 z143))) z124))) z121))) z136))) (z82 (z50 z67 (z44 z30 (z49 (z24 z73 (z25 z40 (z33 (z17 z92 (z15 z51 (z22 z441 z124))) z121))) z136))) z163)))
  (z140 (z96 z74 (z81 z74 (z82 (z50 z67 (z44 z67 (z49 (z24 z73 (z25 z73 (z33 (.S 3 6 0x987650) z121))) z136))) z163))) z277)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case5 : Valid 0x1800601080c402200e 0x40000030028058000 := ⟨t5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t6 : Tree 13 :=
  (.B 4 5 z402 (.B 0 5 z278 (.B 2 6 (z96 z335 (z81 (z50 z157 (z44 (z24 z89 (z25 (.S 1 5 0x98740) (z33 (z17 z64 (z15 (.S 1 5 0xa8740) (z22 (z21 z85 (z20 (.S
  1 5 0xb8740) (z32 (z11 (.T 3 9 10) (z97 (.T 3 9 11) (z137 (.T 3 10 11) (.G 5 0xba921)))) z143))) z124))) z121))) (z49 (z24 z89 (z25 z13 (z33 (z17 z64 (z15
  z37 (z22 (z21 z85 (z20 z56 (z32 (z71 z151 (z62 z125 (z72 z438 z242))) z143))) z124))) z121))) z136))) (z82 (z50 z157 (z44 z30 (z49 (z24 z89 (z25 z40 (z33
  (z17 z64 (z15 z51 (z22 (z21 z85 (z20 z65 (z32 z375 z143))) z124))) z121))) z136))) z163))) (.B 1 6 (z96 z74 (z81 z634 (z82 (z50 z67 (z44 (.P
  0xcba9758643120 0xcba9685743120) (z49 (z24 z73 (z25 z635 (z33 (z17 z92 (z15 z636 (z22 (z21 z130 (z20 z637 (z32 z375 z143))) z124))) z121))) z136)))
  z163))) (z140 (z96 z74 (z81 z74 (z82 (z50 z67 (z44 z67 (z49 (z24 z73 (z25 z73 (z33 (z17 z92 (z15 z92 (z22 z439 z124))) z121))) z136))) z163))) z277)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case6 : Valid 0x800600080c402200e 0x140000130028058000 := ⟨t6, by decide +kernel⟩

def t7 : Tree 13 :=
  (.B 1 5 z376 (.B 3 5 (.B 2 6 z47 (.B 1 6 z638 (z140 (z96 z170 (z81 z639 (z82 (z50 z227 (z44 z640 (z49 (z24 z292 (z25 z641 (z33 (.S 3 6 0x987650) z121)))
  z136))) z163))) z277))) (.G 4 0x5321)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case7 : Valid 0x6000804402200e 0x800000300a8018000 := ⟨t7, by decide +kernel⟩

def t8 : Tree 13 :=
  z377
theorem case8 : Valid 0xa008800402200e 0x40030068018000 := ⟨t8, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t9 : Tree 13 :=
  (.B 2 6 (.B 1 6 (z96 (z50 (z24 z164 (z25 z403 (z33 (z17 z132 (z15 z404 (z22 (z21 z117 (z20 z442 (z32 (z71 z185 (z62 (.S 1 5 0xc6540) (z72 z503 z242)))
  z143))) z124))) z121))) (z44 z504 (z49 (z24 z13 (z25 z403 (z33 (z17 z37 (z15 z404 (z22 (z21 z56 (z20 z442 (z32 z440 z143))) z124))) z121))) z136))) (z81
  (.S 1 5 0x76540) (z82 (z50 z30 (z44 z504 (z49 (z24 z40 (z25 z403 (z33 (z17 z51 (z15 z404 (z22 z441 z124))) z121))) z136))) z163))) (z96 (z50 (z24 z164
  (z25 (z33 (.P 0xcba8769542310 0xcba6987542310) (z19 (.T 1 4 9) z165)) (z33 (z17 z132 (z15 z14 (z22 (z21 z117 (z20 z78 (z32 (z71 z185 (z62 z202 (z72 z503
  z242))) z143))) z124))) z121))) (z44 (z49 (.P 0xcba9768542310 0xcba9687542310) (z34 (.T 1 4 8) z174)) (z49 (z24 z13 (z25 z13 (z33 (z17 z37 (z15 z37 (z22
  (z21 z56 (z20 z56 (z32 z440 z143))) z124))) z121))) z136))) (z81 (z82 (.P 0xcba9867542310 0xcba9867542310) (z59 (.T 1 4 7) z212)) (z82 (z50 z30 (z44 z30
  (z49 (z24 z40 (z25 z40 (z33 (z17 z51 (z15 z51 (z22 z441 z124))) z121))) z136))) z163)))) (.B 1 6 (z140 z377 (z123 (.T 1 4 6) z309)) (z140 z377 z277)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case9 : Valid 0x1c002010808406200e 0xc00b0068018000 := ⟨t9, by decide +kernel⟩

def t10 : Tree 13 :=
  (.T 1 4 5)
theorem case10 : Valid 0x2c022000808406200e 0x1000c01b0068018000 := ⟨t10, by decide +kernel⟩

def t11 : Tree 13 :=
  z310
theorem case11 : Valid 0xe002000808406202e 0x3002c01b0068018000 := ⟨t11, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t12 : Tree 13 :=
  (z96 (z50 (z24 z164 (z25 z403 (z33 (z17 z132 (z15 z404 (z22 (z21 z117 (z20 z442 (z32 (z11 (.T 3 9 10) (z97 (.T 3 9 11) (z137 (.T 3 10 11) (.G 5
  0xba921)))) z143))) z124))) z121))) (z44 z504 (z49 (z24 z13 (z25 z403 (z33 (z17 z37 (z15 z404 (z22 (z21 z56 (z20 z442 (z32 (z71 z125 (z62 (.S 1 5 0xc6540)
  (z72 z438 z242))) z143))) z124))) z121))) z136))) (z81 (.S 1 5 0x76540) (z82 (z50 z30 (z44 z504 (z49 (z24 z40 (z25 z403 (z33 (z17 z51 (z15 z404 (z22 (z21
  z65 (z20 z442 (z32 z375 z143))) z124))) z121))) z136))) z163)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case12 : Valid 0x1800c00200081840e200e 0x3202c01b0068018020 := ⟨t12, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t13 : Tree 13 :=
  (z140 (z96 (z50 (z24 z164 (z25 (z33 (z17 z132 (z15 (.S 1 5 0xa9540) (z22 (z21 z117 (z20 (.S 1 5 0xb9540) (z32 (z71 z185 (z62 (.S 1 5 0xc9540) (z72 (.S 3 6
  0xcba960) z242))) z143))) z124))) (z19 (.T 1 4 9) z165)) (z33 (z17 z132 (z15 z14 (z22 (z21 z117 (z20 z78 (z32 (z71 z185 (z62 z202 (z72 (.S 3 6 0xcba960)
  z242))) z143))) z124))) z121))) (z44 (z49 (z24 z13 (z25 (.S 1 5 0x98540) (z33 (z17 z37 (z15 (.S 1 5 0xa8540) (z22 (z21 z56 (z20 (.S 1 5 0xb8540) (z32 (.S
  3 6 0xba9860) z143))) z124))) z121))) (z34 (.T 1 4 8) z174)) (z49 (z24 z13 (z25 z13 (z33 (z17 z37 (z15 z37 (z22 (z21 z56 (z20 z56 (z32 (.S 3 6 0xba9860)
  z143))) z124))) z121))) z136))) (z81 (z82 (z50 z30 (z44 (.S 1 5 0x87540) (z49 (.P 0xcba9586742310 0xcba9756842310) z136))) (z59 (.T 1 4 7) z212)) (z82
  (z50 z30 (z44 z30 (z49 (z24 z40 (z25 z40 (z33 (z17 z51 (z15 z51 (z22 z439 z124))) z121))) z136))) z163))) (z96 (z81 z74 (z82 z74 (z50 (z44 z67 (z49 z67
  (z18 z203 (z7 z243 (z6 z244 (.G 5 0x87631)))))) (z44 (z49 (z24 z13 (z25 (.S 1 5 0x98540) (z33 (z17 z37 (z15 (.S 1 5 0xa8540) (z22 (z21 z56 (z20 (.S 1 5
  0xb8540) (z32 (z71 z125 (z62 (.S 1 5 0xc8540) (z72 z438 z242))) z143))) z124))) z121))) (z34 (.T 1 4 8) z174)) (z49 (z24 z13 (z25 z13 (z33 (z17 z37 (z15
  z37 (z22 (z21 z56 (z20 z56 (z32 (z71 z125 (z62 z125 (z72 z438 z242))) z143))) z124))) z121))) z136))))) (z81 (z82 (z50 z30 (z44 (.S 1 5 0x87540) (z49 (z24
  z40 (z25 (.S 1 5 0x97540) (z33 (z17 z51 (z15 (.S 1 5 0xa7540) (z22 (z21 z65 (z20 (.S 1 5 0xb7540) (z32 z375 z143))) z124))) z121))) z136))) (z59 (.T 1 4
  7) z212)) (z82 (z50 z30 (z44 z30 (z49 (z24 z40 (z25 z40 (z33 (z17 z51 (z15 z51 (z22 (z21 z65 (z20 z65 (z32 z375 z143))) z124))) z121))) z136))) z163))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case13 : Valid 0x1000c002000818406200e 0x803202c01b0068098020 := ⟨t13, by decide +kernel⟩

def t14 : Tree 13 :=
  (.B 1 6 (z140 (z96 z74 (z81 (.S 1 5 0x76540) (z82 (.P 0xcba9857642310 0xcba9865742310) z163))) (z123 (.T 1 4 6) z309)) (z140 (z96 z74 (z81 z74 (z82 (z50
  z67 (z44 z67 (z49 (z24 z73 (z25 z73 (z33 (z17 z92 (z15 z92 (z22 z439 z124))) z121))) z136))) z163))) z277))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case14 : Valid 0xc002000808406200e 0x1003202c01b0168018020 := ⟨t14, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t15 : Tree 13 :=
  (.B 3 5 (.B 2 6 (z96 (z50 (z24 z164 (z25 (z33 (.P 0xcba8765942310 0xcba5987642310) (z19 (.T 1 4 9) z165)) (z33 (z17 z132 (z15 z14 (z22 (z21 z117 (z20 z78
  (z32 (z71 z185 (z62 z202 (z72 z503 z242))) z143))) z124))) z121))) (z44 (z49 (.P 0xcba9765842310 0xcba9587642310) (z34 (.T 1 4 8) z174)) (z49 (z24 z13
  (z25 z13 (z33 (z17 z37 (z15 z37 (z22 (z21 z56 (z20 z56 (z32 z440 z143))) z124))) z121))) z136))) (z81 (z82 z642 (z59 (.T 1 4 7) z212)) (z82 (z50 z30 (z44
  z30 (z49 (z24 z40 (z25 z40 (z33 (z17 z51 (z15 z51 (z22 z441 z124))) z121))) z136))) z163))) (.B 1 6 (z140 z643 (z123 (.T 1 4 6) z309)) (z140 z377 z277)))
  (.B 2 6 (.B 1 6 z47 (z140 z47 (z96 (z81 z170 (z82 z170 (z28 z48 (z26 z204 (z18 z203 (.G 5 0x76531)))))) (z81 (z82 z642 (z59 (.T 1 4 7) z212)) (z82 (z50
  z30 (z44 z30 (z49 (z24 z40 (z25 z40 (z33 (z17 z51 (z15 z51 (z22 (z21 z65 (z20 z65 (z32 z375 z143))) z124))) z121))) z136))) z163))))) (.B 1 6 (z140 z643
  (z123 (.T 1 4 6) z309)) (z140 (z96 z74 (z81 z74 (z82 (z50 z67 (z44 z67 (z49 (z24 z73 (z25 z73 (z33 (z17 z92 (z15 z92 (z22 z439 z124))) z121))) z136)))
  z163))) z277))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case15 : Valid 0x8002000808402200e 0x400c00b0068058000 := ⟨t15, by decide +kernel⟩

def t16 : Tree 13 :=
  (.B 1 5 (.B 3 5 z377 (.B 4 5 (.T 1 4 5) (.G 4 0x5432))) (.B 3 5 z377 (.G 4 0x5321)))
theorem case16 : Valid 0x2000800402200e 0x800c00b00e8018000 := ⟨t16, by decide +kernel⟩

def t17 : Tree 13 :=
  (.B 2 3 (.T 0 2 3) (.B 2 4 z376 (.B 3 4 z644 (.G 4 0x4321))))
theorem case17 : Valid 0x800400200e 0x20010008038000 := ⟨t17, by decide +kernel⟩

def t18 : Tree 13 :=
  z505
theorem case18 : Valid 0x10000004002016 0x8000000008 := ⟨t18, by decide +kernel⟩

def t19 : Tree 13 :=
  (.T 0 1 2)
theorem case19 : Valid 0xc00a006 0x10008000000018 := ⟨t19, by decide +kernel⟩

def t20 : Tree 13 :=
  (.P 0xcba9876524301 0xcba9876532401)
theorem case20 : Valid 0x20010004032006 0x10008008008018 := ⟨t20, by decide +kernel⟩

def t21 : Tree 13 :=
  (.P 0xcba9876514302 0xcba9876532041)
theorem case21 : Valid 0x40030064012006 0x30008008028018 := ⟨t21, by decide +kernel⟩

def t22 : Tree 13 :=
  (.P 0xcba9876504213 0xcba9876530214)
theorem case22 : Valid 0x800b0024012006 0x70008048028018 := ⟨t22, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t23 : Tree 13 :=
  (.B 1 5 (.B 3 5 (.T 1 3 5) (.B 4 5 (.B 0 5 z310 (.B 2 6 (z140 (.T 2 3 6) (z123 (.B 0 6 z189 (z96 (.S 2 5 0x76530) (z81 (z82 z206 (z59 (z50 z506 (z44 z378
  (z34 (z24 z443 (z25 z213 (z19 (z17 z444 (z15 z145 (z12 (z21 z445 (z20 z148 (z16 z68 z42))) z41))) z52))) z84))) (z101 z257 z149))) (z59 (z50 z506 (z44 (.P
  0xcba9786540213 0xcba9786540213) (z34 (z24 z443 (z25 (.P 0xcba8796540213 0xcba7986540213) (z19 (z17 z444 (z15 (.P 0xcb987a6540213 0xcb7a986540213) (z12
  (z21 z445 (z20 (.P 0xca987b6540213 0xc7ba986540213) (z16 z68 z42))) z41))) z52))) z84))) z134)))) (.B 0 6 z189 z219))) (.B 1 6 z446 (z123 (z96 z563 (z81
  z645 (z59 (z50 z564 (z44 z646 (z34 (z24 z647 (z25 z648 (z19 (z17 z649 (z15 z650 (z12 (z21 z651 (z20 z652 (z16 z68 z42))) z41))) z52))) z84))) z134)))
  z228)))) (.B 0 5 z310 z336))) (.B 3 5 (.T 2 3 5) (.B 4 5 (.B 0 5 z278 (.B 2 6 (z140 (.T 2 3 6) (z123 (z96 (.S 2 5 0x76530) (z81 (z82 z206 (z59 (z50 z506
  (z44 (z49 z186 (z34 (z24 z443 (z25 z311 (z19 (z17 z444 (z15 z293 (z12 (z21 z445 (z20 z312 (z16 z68 z42))) z41))) z52))) (z57 z258 z107))) (z34 (z24 z443
  (z25 z13 (z19 (z17 z444 (z15 z37 (z12 (z21 z445 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (z101 z257 z149))) (z59 (z50 z506 (z44 z30 (z34 (z24 z443
  (z25 z40 (z19 (z17 z444 (z15 z51 (z12 (z21 z445 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))) (.B 0 6 z189 z219))) (.B 1 6 (z140 z294 (z123 (z96
  z563 (z81 z653 (z59 (z50 z564 (z44 z654 (z34 (z24 z73 (z25 z635 (z19 (z17 z92 (z15 z636 (z12 (z21 z130 (z20 z637 (z16 z68 z42))) z41))) z52))) z84)))
  z134))) (.B 0 6 z295 z219))) (z123 (z96 z563 (z81 z74 (z59 (z50 z564 (z44 z67 (z34 (z24 z647 (z25 z73 (z19 (z17 z649 (z15 z92 (z12 (z21 z651 (z20 z130
  (z16 z68 z42))) z41))) z52))) z84))) z134))) z228)))) (.B 0 5 z278 z336))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case23 : Valid 0x800000300a4012006 0xf0088048028018 := ⟨t23, by decide +kernel⟩

def t24 : Tree 13 :=
  (.B 1 5 z376 (.B 4 5 (.B 2 6 z47 (.B 1 6 z638 (z123 (z96 z170 (z81 z639 (z59 (z50 z227 (z44 z640 (z34 (z24 z292 (z25 z641 (z19 (z17 z379 (z15 (.P
  0xcb98765a43120 0xcb5a987643120) (z12 (z21 z405 (z20 (.P 0xca98765b43120 0xc5ba987643120) (z16 z68 z42))) z41))) z52))) z84))) z134))) z228))) (.G 4
  0x5421)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case24 : Valid 0x30024012006 0x800f00880c8028018 := ⟨t24, by decide +kernel⟩

def t25 : Tree 13 :=
  (.T 1 3 5)
theorem case25 : Valid 0x1c00c01900c4052006 0x30028028028018 := ⟨t25, by decide +kernel⟩

def t26 : Tree 13 :=
  z402
theorem case26 : Valid 0x2c02c00900c4052006 0x100030128028028018 := ⟨t26, by decide +kernel⟩

def t27 : Tree 13 :=
  z310
theorem case27 : Valid 0xe00c00900c4052026 0x300230128028028018 := ⟨t27, by decide +kernel⟩

def t28 : Tree 13 :=
  z294
theorem case28 : Valid 0x3800c00c02901c40d2006 0x320230128028028038 := ⟨t28, by decide +kernel⟩

def t29 : Tree 13 :=
  z406
theorem case29 : Valid 0x5800c04c00901c40d2006 0x200320230328028028038 := ⟨t29, by decide +kernel⟩

def t30 : Tree 13 :=
  z295
theorem case30 : Valid 0x1c00c00c00901c40d2046 0x600320630328028028038 := ⟨t30, by decide +kernel⟩

def t31 : Tree 13 :=
  z335
theorem case31 : Valid 0x2001800c00c00903c40d2006 0x640320630328028028078 := ⟨t31, by decide +kernel⟩

def t32 : Tree 13 :=
  z447
theorem case32 : Valid 0x1001800c00c00901c41d2006 0x200640320630328228028078 := ⟨t32, by decide +kernel⟩

def t33 : Tree 13 :=
  z259
theorem case33 : Valid 0xc001800c08c04901c40d2006 0x300640320630328228128078 := ⟨t33, by decide +kernel⟩

def t34 : Tree 13 :=
  z157
theorem case34 : Valid 0x4004801800c00c04905c40d2086 0xb00640320e30328228128078 := ⟨t34, by decide +kernel⟩

def t35 : Tree 13 :=
  z279
theorem case35 : Valid 0x2004801800c00c04901c42d2086 0x400b00640320e30328628128078 := ⟨t35, by decide +kernel⟩

def t36 : Tree 13 :=
  z214
theorem case36 : Valid 0x18004801800c10c0c901c40d2086 0x600b00640320e30328628328078 := ⟨t36, by decide +kernel⟩

def t37 : Tree 13 :=
  z89
theorem case37 : Valid 0x8009004801800c00c0c909c40d2186 0x1600b00640321e30328628328078 := ⟨t37, by decide +kernel⟩

def t38 : Tree 13 :=
  z175
theorem case38 : Valid 0x4009004801800c00c0c901c44d2186 0x801600b00640321e30328e28328078 := ⟨t38, by decide +kernel⟩

def t39 : Tree 13 :=
  z448
theorem case39 : Valid 0x10009004801800c00c1c901c40d2186 0xc01600b00640321e30328e28728078 := ⟨t39, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t40 : Tree 13 :=
  (z38 z171 (z17 z64 (z15 z153 (z22 z251 (z12 (z29 z260 (z21 z85 (z20 z152 (z32 z215 (z16 z407 (z43 z313 (z71 z151 (z62 z245 (z72 z380 (z108 z449 (z28 z133
  (z26 (z4 (z1 (z3 z114 (z0 (z31 z207 (z27 z190 z69)) z23)) (z3 z114 (z11 z110 z229))) (z3 z14 (z11 z110 z109))) (z18 z47 (z9 z30 (z7 z261 (z6 z126 (z4 (z1
  (z5 (z2 (z3 (z0 (z31 z141 (z27 z190 z69)) (z8 (z31 z141 (z53 z314 z220)) (z10 z450 z118))) (z0 z261 z23)) (z3 (z8 (z31 z141 (z53 z314 z220)) (z11 z110
  z451)) (z0 z47 z23))) (z2 z30 z55)) (z3 (z0 z565 (z11 z110 z296)) (z11 z110 z229))) (z1 z261 z35)))))))))))))))))) (z29 z260 (z21 z85 (z20 z152 (z32 z215
  (z16 z76 (z43 z313 (z71 z151 (z62 z245 (z72 z380 (z108 z449 (z28 z133 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z315 z23)) z35)) (z7 z47 (z6 z126 (z4 (z5 z70
  (z2 (z3 z114 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55)) (z1 z47 z35))))) (z9 z450 (z7 (z4 (z3 z114 (z0 (z31 z207 (z27 z262 z69)) z23)) (z1 z261
  z35)) (z6 z126 (z4 (z1 (z3 z114 (z0 (z31 z207 (z27 z190 z69)) z23)) (z5 z70 (z2 (z3 z114 (z10 (z11 z158 z229) (.H 3097579155090))) z55))) (z1 (z5 z208 (z3
  (z0 (z8 z111 (z11 z66 z159)) (z8 z111 z507)) (z0 (z11 z66 z109) z23))) z35)))))) (z18 z47 (z9 z30 (z7 z261 (z6 z126 (z4 (z1 (z5 (z3 (z0 (z31 z141 (z27
  z190 z69)) (z8 (z31 z141 (z53 z314 z220)) z408)) (z0 z47 z23)) (z2 z30 z55)) (z5 (z2 z655 (z3 (z8 (z31 z141 (z53 z314 z220)) (z11 z90 z451)) (z8 z208
  z316))) (z2 z30 z55))) (z1 z261 z35)))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case40 : Valid 0x20009004801800c20c0c901c40d2186 0x1c01600b00640321e31328e28728078 := ⟨t40, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t41 : Tree 13 :=
  (z38 z171 (z17 z64 (z15 z153 (z22 z251 (z12 z14 (z29 z260 (z21 z85 (z20 z152 (z32 z215 (z16 z78 (z43 z313 (z71 z151 (z62 z245 (z72 z380 (z108 z449 (z28
  z133 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z315 z23)) z35)) (z7 z47 (z6 z126 (z4 (z5 z70 (z2 (z3 z114 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55))
  (z1 z47 z35))))) (z9 z450 (z7 (z4 (z3 z114 (z0 (z31 z207 (z27 z262 z69)) z23)) (z1 z261 z35)) (z6 z126 (z4 (z1 (z3 z114 (z0 (z31 z207 (z27 z190 z69))
  z23)) (z5 z70 z452)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35)))))) (z18 z47 (z9 z30 (z7 z261 (z6 z126 (z4 (z1 (z5 (z2 (z3 (z0 (z31 z141 (z27 z190 z69))
  (z8 (z10 z450 (.H 3086593206738)) z408)) (z0 z47 z23)) (z3 (z0 (z8 (z10 z14 (z11 z90 z135)) (z11 z90 z451)) (z8 (z31 z141 (z53 z314 z220)) z408)) (z0 z47
  z23))) (z2 z30 z55)) (z5 (z2 z655 (.H 2888233916370)) z566)) (z1 z47 z35)))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case41 : Valid 0x9004801800c00c0c901c40d2186 0x3c01600b00640323e31328e28728078 := ⟨t41, by decide +kernel⟩

def t42 : Tree 13 :=
  z89
theorem case42 : Valid 0x8008004801800c00c0c909c40d2086 0x1700b00640321e30328628328178 := ⟨t42, by decide +kernel⟩

def t43 : Tree 13 :=
  z175
theorem case43 : Valid 0x4008004801800c00c0c901c44d2086 0x801700b00640321e30328e28328178 := ⟨t43, by decide +kernel⟩

def t44 : Tree 13 :=
  z448
theorem case44 : Valid 0x10008004801800c00c1c901c40d2086 0xc01700b00640321e30328e28728178 := ⟨t44, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t45 : Tree 13 :=
  (z17 z64 (z15 z153 (z22 z251 (z12 (z29 z263 (z21 z85 (z20 z152 (z32 z215 (z16 z407 (z43 z409 (z71 z151 (z62 z245 (z72 z380 (z58 (.S 4 5 0xca932) (z108 (.S
  0 5 0xc9721) (z28 z133 (z26 (z6 z63 (z5 z112 (z2 (z8 (z53 (.S 7 5 0xba530) (z87 (z97 z317 z453) z454)) (z11 z110 z159)) z55))) (z18 z47 (z9 (z7 (z6 z63
  (z4 z656 (z1 z567 (z5 z112 (z3 (z10 z113 (z11 z110 z455)) (z0 z47 z23)))))) (z6 z63 (z4 z656 (z1 z567 (z5 z112 (z2 (z3 (z10 z113 (z11 z110 z455)) (z0 (z8
  (z11 z110 (z31 (z27 (.B 5 12 (.S 5 5 0xcb821) (.B 6 12 (.S 6 5 0xcba21) (.G 5 0xc6530))) (z87 z297 z456)) (z27 z567 z69))) (z11 z110 z159)) z23))
  z55)))))) (z7 z47 z79)))))))))))))))) (z29 z263 (z21 z85 (z20 z152 (z32 z215 (z16 z76 (z43 z409 (z28 z133 (z26 (z9 (z7 (z3 z86 (z0 (z31 z138 (z27 z262
  z69)) z23)) (z6 z63 (z4 z83 (z1 (z3 z86 (z0 (z31 z138 (z27 z190 z69)) z23)) (z5 z112 (z2 (z3 z86 (z10 (z11 z158 z337) (.H 204884958642))) z55)))))) (z7
  (z6 z63 (z5 z112 (z2 (z3 (z8 z111 (z10 (z11 z158 z159) z118)) (z0 (z10 z45 z298) z23)) z55))) z79)) (z18 z47 (z9 (z7 (z6 z63 (z4 (z5 z112 (z2 z61 z55))
  (z1 z47 (z3 (z10 z113 (z31 z191 (z27 (z87 z194 (.H 3341344748656)) z69))) (z0 z47 z23))))) (z6 z63 (z4 (z5 z112 (z2 z61 z55)) (z1 (z5 z112 (z3 (z0 (z10
  z113 (z11 z66 z455)) (z10 z113 z338)) (z0 (z31 z76 (z27 z190 z69)) z23))) (z5 z112 (z2 (z3 (z31 z191 (z87 (z97 z317 z457) (.H 204886848210))) (z10 (z11
  z158 z337) (.H 204884958642))) z55)))))) (z7 z47 z79)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case45 : Valid 0x22008004801800c20c0c901c40d2286 0x1c01700b00640321e31328e28728178 := ⟨t45, by decide +kernel⟩

def t46 : Tree 13 :=
  z64
theorem case46 : Valid 0x10020008004801800c20c0c911c40d2086 0x1e01700b00640321e31328e28728378 := ⟨t46, by decide +kernel⟩

def t47 : Tree 13 :=
  z153
theorem case47 : Valid 0x8020008004801800c20c0c901c48d2086 0x1001e01700b00640321e31329e28728378 := ⟨t47, by decide +kernel⟩

def t48 : Tree 13 :=
  z251
theorem case48 : Valid 0x20020008004801800c20c2c901c40d2086 0x1801e01700b00640321e31329e28f28378 := ⟨t48, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t49 : Tree 13 :=
  (z29 z14 (z21 z85 (z20 z152 (z32 z215 (z16 z407 (z43 (z28 z133 (z26 (z9 (z4 z83 (z3 z86 (z11 z110 z109))) (z7 (z6 z63 (z4 (z1 (z5 z70 (z2 z46 z55)) (z3
  z114 (z11 z110 z229))) (z1 (z3 z14 (z0 z318 z23)) z35))) z79)) (z18 z47 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 (z11 z110 z135)) z23))) (z1 z47 z35)) (z6
  z63 (z4 (z1 (z3 z99 (z0 (z27 z190 (z53 (.T 0 7 11) (.H 3319270818844))) z23)) (z3 z99 (z11 z110 z229))) (z3 z14 (z11 z110 z109))))) (z7 z47 z79))))) (z28
  z133 (z26 (z9 (z4 z83 (z3 z86 (z11 z110 z109))) (z7 (z6 z63 (z4 (z1 (z5 z70 (z2 z46 z55)) (z3 z114 (z11 z110 z229))) (z1 (z3 z14 (z0 z318 z23)) z35)))
  z79)) (z18 z47 (z9 (z4 (z1 (z3 z99 (z0 (z31 z166 (z27 z190 z69)) z23)) (z3 z99 (z11 z110 z229))) (z3 z14 (z11 z110 z109))) (z7 z47 z79)))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case49 : Valid 0x40020008004801800c60c0c901c40d2086 0x3801e01700b00640321e33329e28f28378 := ⟨t49, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t50 : Tree 13 :=
  (z29 (z21 z85 (z20 z152 (z32 z215 (z16 z76 (z43 z319 (z28 z133 (z26 (z18 (z9 (z6 z63 (z4 z83 (z1 (z5 z36 (z2 (z8 z230 (z10 (z11 z158 z159) z118)) z55))
  z35))) (z7 z47 z79)) (z9 (z7 (z4 z83 (z1 (z31 z138 (z27 z410 z69)) z35)) (z6 z63 (z4 z83 (z1 (z0 (z31 z138 (z27 z190 z69)) (z8 z230 z507)) z35)))) (z7 (z6
  z63 (z4 (z5 z70 (z2 (z8 z230 (z10 (z11 z158 z159) z118)) z55)) (z1 (z0 z318 (z8 z230 (z31 (z27 z410 (z53 z339 (.H 3341310739996))) (z27 z410 z69))))
  z35))) z79))) (z18 z47 (z9 (z7 (z6 z63 (z4 (z5 (z2 z61 (z31 z166 (z27 (z53 (z87 z194 (z97 z252 z508)) z220) z69))) (z2 z61 z55)) (z1 z47 z35))) (z6 z63
  (z4 (z1 (z2 z61 (z0 (z8 z230 (z11 z66 z451)) (z8 z230 z507))) (z5 (z31 z166 (z53 (z97 z252 (.H 204886650212)) z220)) (z2 z61 z55))) (z1 (z0 (z31 (z27 z190
  (z87 z297 z456)) (z27 z190 z69)) (z8 z230 z507)) z35)))) (z7 z47 z79)))))))))) (z32 z215 (z43 z76 (z28 z133 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66
  z109) z23)) z35)) (z7 (z4 (z3 z114 (z0 (z10 z45 z298) z23)) (z1 (z3 (z31 z264 (z27 z410 z69)) (z0 z318 z23)) z35)) z79)) (z18 z47 (z9 (z7 (z6 z63 (z4 (z5
  (z2 z61 (z3 z99 (z0 (z8 (z10 z45 (z11 z155 z135)) z316) z23))) (z2 z61 z55)) (z1 z47 z35))) (z6 z63 (z4 (z1 (z3 z99 (z0 (z31 z166 (z27 z190 z69)) z23))
  (z5 (z3 z99 (z8 (z11 z155 z229) z316)) (z2 z61 z55))) (z1 (z3 (z0 (z31 z191 (z27 z190 z69)) (z10 z113 z338)) (z0 (z11 z66 z109) z23)) z35)))) (z7 z47
  z79))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case50 : Valid 0x20008004801800c20c0c901c40d2086 0x7801e01700b00640325e33329e28f28378 := ⟨t50, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t51 : Tree 13 :=
  (z38 (z17 z64 (z15 z153 (z22 z251 (z12 z299 (z29 z263 (z21 z85 (z20 z152 (z32 z215 (z16 z458 (z43 z409 (z28 z133 (z26 (z18 (z9 (z6 z63 (z5 z112 (z2 (z3
  z86 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55))) (z7 z47 z79)) (z9 (z7 (z3 z86 (z0 (z31 z138 (z27 z262 z69)) z23)) (z6 z63 (z1 (z3 z86 (z0 (z31
  z138 (z27 z190 z69)) z23)) (z5 z112 z452)))) (z7 (z6 z63 (z1 (z5 z112 (z2 z46 z55)) (z5 z112 (z3 (z0 (z8 z111 (z10 z45 z118)) (z8 z111 z568)) (z0 (z10 z45
  z298) z23))))) z79))) (z18 z47 (z9 (z7 (z6 z63 (z4 (z5 z112 (z2 z61 z55)) (z1 z47 (z3 (z10 z113 (z31 z191 (z27 (z87 z194 (.H 3341344748656)) z69))) (z0
  z47 z23))))) (z6 z63 (z4 (z5 z112 (z2 z61 z55)) (z1 (z5 z112 (z3 (z0 (z10 z113 (z11 z66 z455)) (z10 z113 z338)) (z0 (z11 z66 z459) z23))) (z5 z112
  z452))))) (z7 z47 z79))))))))))))))) (z17 z64 (z15 z153 (z22 z251 (z12 z299 (z29 z14 (z28 z133 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35))
  (z7 (z4 (z3 z114 (z0 (z10 z45 z298) z23)) (z1 (z2 z46 (.G 5 0x98540)) z35)) z79)) (z18 z47 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 (.H 3131965497712))
  z23))) (z1 z47 z35)) (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 (.H 3120979549360)) z23))) (z2 z61 z300)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35))) (z7 z47
  z79)))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case51 : Valid 0x8004801800c00c0c901c40d2086 0x3c01700b00640323e31328e28728178 := ⟨t51, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t52 : Tree 13 :=
  (z24 z89 (z25 z175 (z33 z411 (z19 z569 (z38 z171 (z17 z64 (z15 z153 (z22 z381 (z12 z657 (z29 z260 (z21 z85 (z20 z152 (z32 z509 (z16 z658 (z43 z313 (z71
  z151 (z62 z245 (z72 (.P 0xba98c75643210 0x8cba975643210) (z58 (.P 0xba97c85634120 0x8cba795634120) (z28 z133 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z315
  z23)) z35)) (z7 z47 (z6 z126 (z4 (z5 z70 (z2 (z3 z114 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55)) (z1 z47 z35))))) (z9 (z4 z83 (z1 (z3 z86 (z0
  (z11 z66 z109) z23)) z35)) (z7 (z4 (z3 z114 (z0 (z31 z207 (z27 z262 z69)) z23)) (z1 z167 z35)) (z6 z126 (z4 (z1 (z3 z114 (z0 (z31 z207 (z27 z190 z69))
  z23)) (z5 z70 (z2 (z3 z114 (z10 (z11 z158 z229) z460)) z55))) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35)))))) (z18 z47 (z9 z246 (z7 z167 (z6 z126 (z4 (z1
  (z5 (z2 (z3 (z0 (z31 z141 (z27 z190 z69)) (z8 (z31 z141 (z53 z314 z220)) z408)) (z0 z167 z23)) (z3 (z0 (z8 (z10 (.P 0xcb9a786534120 0xcb9a786534120) (z11
  z90 z135)) (z11 z90 z510)) (z8 (z31 z141 (z53 z314 z220)) z408)) (z0 z47 z23))) (z2 z246 z55)) (z5 (z3 (z0 z14 (z11 z90 z296)) (z8 (z11 z155 z229) z316))
  z566)) (z1 z47 z35)))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case52 : Valid 0x11004801800c10c04901c40d2186 0xe00b00640320e30b28628328078 := ⟨t52, by decide +kernel⟩

def t53 : Tree 13 :=
  z89
theorem case53 : Valid 0x8010004801800c10c04909c40d2086 0xf00b00640320e30b28628328178 := ⟨t53, by decide +kernel⟩

def t54 : Tree 13 :=
  z175
theorem case54 : Valid 0x4010004801800c10c04901c44d2086 0x800f00b00640320e30b28e28328178 := ⟨t54, by decide +kernel⟩

def t55 : Tree 13 :=
  z411
theorem case55 : Valid 0x10010004801800c10c14901c40d2086 0xc00f00b00640320e30b28e28728178 := ⟨t55, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t56 : Tree 13 :=
  (z38 (.P 0xcba7895634120 0xcba7895634120) (z17 z64 (z15 z153 (z22 z381 (z29 (z21 z85 (z20 z152 (z32 z509 (z43 z319 (z28 z133 (z26 (z9 (z7 (z4 z83 (z1 (z31
  z138 (z27 z410 z69)) z35)) (z4 z83 (z2 z60 z195))) (z4 z13 (z2 z60 z91))) (z18 z47 (z9 (z7 (z4 (z2 z60 (z31 z166 (z27 (z87 z194 (.H 3331545227426)) z69)))
  (z1 z47 z35)) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z7 z47 z93))))))))) (z28 z133 (z26 (z9 (z7 (z4 z83 (z1 (z3 z86 (z0 z318 z23)) z35)) (z4 z83 (z2
  z60 z195))) (z4 z13 (z2 z60 z91))) (z18 z47 (z9 (z7 (z4 (z2 z60 (z3 z99 (z0 (z10 z45 z340) z23))) (z1 z47 z35)) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195)))
  (z7 z47 z93))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case56 : Valid 0x20010004801800c30c04901c40d2086 0x1c00f00b00640320e31b28e28728178 := ⟨t56, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t57 : Tree 13 :=
  (z17 z64 (z15 z153 (z22 z381 (z12 z14 (z29 z263 (z21 z85 (z20 z152 (z32 z509 (z16 z78 (z43 z409 (z28 z133 (z26 (z18 (z9 (z6 z94 (z5 z112 (z2 (z3 z86 (z0
  (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55))) (z7 z47 z93)) (z9 (z7 (z3 z86 (z0 (z31 z138 (z27 z262 z69)) z23)) (z6 z94 (z4 z83 (z1 (z3 z86 (z0 (z31
  z138 (z27 z190 z69)) z23)) (z5 z112 (z2 (z3 z86 (z10 (z11 z158 z337) z511)) z55)))))) (z7 (z1 (z3 (z31 z264 (z27 z410 z69)) (z0 z318 z23)) (z5 z112 (z3
  (z0 (z31 z264 (z27 z262 z69)) (z8 z111 z568)) (z0 (z10 z45 z176) z23)))) z93))) (z18 z47 (z9 (z7 (z6 (z4 (z3 z99 (z0 (z31 z166 (z27 z262 z69)) z23)) (z1
  z47 (z3 (z0 (z31 z191 (z27 z262 z69)) (z8 (z31 z191 (z53 (.S 7 5 0xba830) z220)) z408)) (z0 z47 z23)))) (z4 (z5 z112 (z2 z61 z55)) (z1 z47 (z3 (z10 z113
  (z31 z191 (z27 (z87 z194 (.H 3342565188002)) z69))) (z0 z47 z23))))) (z6 (z3 (z31 z191 (z53 (z87 z196 (.H 204886649888)) z220)) (z8 (z10 z102 z511) z316))
  (z4 (z5 z112 (z2 z61 z55)) (z1 (z5 z112 (z3 (z0 (z10 z113 (z11 z66 (.H 624965750468))) (z10 z113 z512)) (z0 (z11 z66 z459) z23))) (z5 z112 (z2 (z3 (z31
  z191 (z87 (z97 z317 z457) (.H 204886649888))) (z10 (z11 z158 z337) z511)) z55)))))) (z7 z47 z93)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case57 : Valid 0x2010004801800c10c04901c40d2286 0x3c00f00b00640322e31b28e28728178 := ⟨t57, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t58 : Tree 13 :=
  (z17 z64 (z15 z153 (z22 z381 (z12 z14 (z29 z14 (z28 z133 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35)) (z7 (z4 (z3 z114 (z0 (z10 z45 z176)
  z23)) (z1 (z2 z46 z91) z35)) z93)) (z18 z47 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z340) z23))) (z1 z47 z35)) (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 z513)
  z23))) (z2 z61 z247)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35))) (z7 z47 z93))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case58 : Valid 0x10004801800c10c04901c40d2086 0x3e00f00b00640322e31b28e28728378 := ⟨t58, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t59 : Tree 13 :=
  (z57 (z24 z89 (z25 z175 (z33 z411 (z19 z13 (z38 z171 (z17 z64 (z15 z153 (z22 z381 (z12 z37 (z29 z260 (z21 z85 (z32 z509 (z16 z56 (z43 z313 (z28 z133 (z26
  (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z315 z23)) z35)) (z7 z47 (z6 z126 (z4 (z5 z70 (z2 (z3 z114 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55)) (z1 z47
  z35))))) (z7 (z4 (z3 z114 (z0 (z31 z207 (z27 z262 z69)) z23)) (z1 (z3 z14 (z0 z318 z23)) z35)) (z6 z126 (z4 (z1 (z3 z114 (z0 (z31 z207 (z27 z190 z69))
  z23)) (z5 z70 z452)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35))))) (z18 z47 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z127) z23))) (z1 z47 z35)) (z6 z126
  (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 z341) z23))) (z2 z61 (.H 2911566289756))) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35)))) (z7 z47 (z4 (z1 (z3 (z11 z90
  (z31 z141 (z27 (z97 z177 z342) z69))) (z0 z47 z23)) (z5 (z3 (z0 z14 (z11 z90 z296)) (z8 (z11 z155 z229) z316)) z566)) (z1 z47 z35)))))))))))))))))))))
  (z24 z89 (z25 z175 (z33 z411 (z19 z13 (z38 z13 (z17 z64 (z22 z381 (z12 z37 (z29 z37 (z28 z133 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35))
  (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93)) (z18 z47 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253) z23))) (z1 z47 z35)) (z6 (z4 (z1 z13 (z2 z61 z247)) (z5
  (z2 z120 z195) z514)) (.H 2689874625678))) (z7 z47 z93)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case59 : Valid 0x4801800c00c04901c40d2086 0x1e00b00640321e30b28628328078 := ⟨t59, by decide +kernel⟩

def t60 : Tree 13 :=
  z157
theorem case60 : Valid 0x4004001800c00c04905c40d2006 0xb80640320e303282281280f8 := ⟨t60, by decide +kernel⟩

def t61 : Tree 13 :=
  z279
theorem case61 : Valid 0x2004001800c00c04901c42d2006 0x400b80640320e303286281280f8 := ⟨t61, by decide +kernel⟩

def t62 : Tree 13 :=
  z214
theorem case62 : Valid 0x18004001800c10c0c901c40d2006 0x600b80640320e303286283280f8 := ⟨t62, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t63 : Tree 13 :=
  (z57 z30 (z24 z89 (z25 z175 (z33 z448 (z19 (z38 z412 (z17 z64 (z15 z153 (z22 z251 (z12 (z29 z515 (z28 z133 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z315
  z23)) z35)) (z7 z47 z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z18 z47 z106)))) (z29 (z21 z85 (z20 z152 (z32 z215 (z16 z76 (z43 (z28 z133 (z26 (z18
  (z9 (z7 (z4 z83 (z1 (.S 6 5 0x98721) z35)) (z6 z63 (z4 z83 (z1 (z5 z36 (z2 (z3 z86 (z0 z315 (z10 (z11 z158 (z31 z138 (z27 z516 (z87 (z97 z317 z570) (z137
  z231 (.H 3121047577372)))))) (z27 z516 (z53 (z87 z76 (.H 3341344752220)) (z87 (z97 z317 z453) z454)))))) z55)) z35)))) (z7 z47 z79)) (z9 (z7 z30 (z6 z63
  z178)) (z6 z63 z221))) (z18 z47 z106))) (z28 z133 (z26 (z18 (z9 (z4 z83 (z1 (z31 z138 (z27 z516 z69)) z35)) (z7 z47 z79)) (z9 (z7 z30 (z6 z63 z178)) (z6
  z63 z221))) (z18 z47 z106)))))))) (z28 z133 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z315 z23)) z35)) (z7 z47 z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63
  z221))) (z18 z47 z106))))))))) (z38 (z17 z64 (z15 z153 (z22 z251 (z12 z14 (z29 (z21 z85 (z20 z152 (z32 z215 (z16 z78 (z43 z142 (z28 z133 (z26 (z18 (z9 (z6
  z63 (z31 z138 (z27 (z53 z115 z461) z69))) (z7 z47 z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z18 z47 z106)))))))) (z28 z133 (z26 (z18 (z9 (z6 z63
  (z3 z86 (z0 (z8 z39 z413) z23))) (z7 z47 z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z18 z47 z106)))))))) (z28 z133 (z26 (z18 (z9 (z6 z63 (z4 z83
  (z1 (z5 z36 z382) z35))) (z7 z47 z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z18 z47 z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case63 : Valid 0x8004001800c00c0c901c40d2006 0x1600b80640321e303286283280f8 := ⟨t63, by decide +kernel⟩

def t64 : Tree 13 :=
  z246
theorem case64 : Valid 0x11004001800c10c04901c40d2106 0xe00b80640320e30b286283280f8 := ⟨t64, by decide +kernel⟩

def t65 : Tree 13 :=
  z89
theorem case65 : Valid 0x8010004001800c10c04909c40d2006 0xf00b80640320e30b286283281f8 := ⟨t65, by decide +kernel⟩

def t66 : Tree 13 :=
  z175
theorem case66 : Valid 0x4010004001800c10c04901c44d2006 0x800f00b80640320e30b28e283281f8 := ⟨t66, by decide +kernel⟩

def t67 : Tree 13 :=
  z13
theorem case67 : Valid 0x10010004001800c10c14901c40d2006 0xc00f00b80640320e30b28e287281f8 := ⟨t67, by decide +kernel⟩

def t68 : Tree 13 :=
  (.P 0xcba7986534120 0xcba8796534120)
theorem case68 : Valid 0x20010004001800c30c04901c40d2006 0x1c00f00b80640320e31b28e287281f8 := ⟨t68, by decide +kernel⟩

def t69 : Tree 13 :=
  z64
theorem case69 : Valid 0x10002010004001800c10c04911c40d2206 0x3c00f00b80640322e31b28e287281f8 := ⟨t69, by decide +kernel⟩

def t70 : Tree 13 :=
  z153
theorem case70 : Valid 0x8002010004001800c10c04901c48d2206 0x1003c00f00b80640322e31b29e287281f8 := ⟨t70, by decide +kernel⟩

def t71 : Tree 13 :=
  z37
theorem case71 : Valid 0x20002010004001800c10c24901c40d2206 0x1803c00f00b80640322e31b29e28f281f8 := ⟨t71, by decide +kernel⟩

def t72 : Tree 13 :=
  z659
theorem case72 : Valid 0x40002010004001800c50c04901c40d2206 0x3803c00f00b80640322e33b29e28f281f8 := ⟨t72, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t73 : Tree 13 :=
  (z21 z85 (z20 z152 (z32 z56 (z16 z571 (z43 z142 (z71 z151 (z62 z245 (z72 z125 (z58 z572 (z28 z133 (z26 (z18 (z9 (z7 (z31 z138 (z27 (.S 6 5 0xb8721) z69))
  (z6 z94 (z4 z83 (z1 (z31 z138 (z27 z516 z69)) (z2 (z31 z138 (z27 (z53 z115 (z87 (z97 z317 z457) z454)) z69)) (z0 z14 (z8 (z10 z14 (.H 3133185940622)) (z11
  z95 z510)))))))) (z7 z47 z93)) (z9 (z7 z246 (z6 z94 (z4 z83 (z1 (z11 z95 (z31 z138 (z27 (z97 z177 z462) z69))) (z5 (z31 z138 (z53 (z97 z252 z457) (.H
  204886847886))) (z2 z246 z55)))))) (z7 (z6 (z4 (z1 (z5 z70 (z2 z46 (z3 z114 (z0 z318 (z8 (z10 z102 (z11 z95 z135)) (z10 z167 z463)))))) (z5 z70 (z0 (z31
  z207 (z27 z262 z69)) (z11 z95 (.H 3109959592348))))) (z1 z167 (z5 (z2 z120 (z3 z14 (z0 z573 (z8 (z10 z102 z343) (z11 z95 (.H 2911634314204)))))) (z0 z573
  (z8 z14 z568))))) (z4 (z1 (z5 z70 (z2 z46 z55)) (z5 z70 (z0 (z10 z45 (z11 z95 (.H 624965750468))) (z11 z95 (.H 3109959592348))))) (z1 z167 (z5 (z2 (z3 z14
  (z0 z573 (z8 (z10 (z31 (z27 (z53 z339 (z87 z194 z454)) (z53 z339 (.G 5 0xb7640))) (z27 z167 z69)) (z11 z95 (.H 2923874713802))) (z10 z167 z118)))) (z3 z14
  (z8 (z10 z14 z343) (z11 z95 z510)))) (z2 z167 z55))))) z93))) (z18 z47 z106))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case73 : Valid 0x4002010004001800c10c04901c40d2606 0x7803c00f00b80640326e33b29e28f281f8 := ⟨t73, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t74 : Tree 13 :=
  (z21 z85 (z20 z152 (z32 z56 (z16 z571 (z43 z76 (z71 z151 (z62 z245 (z72 z125 (z58 z572 (z28 z133 (z26 (z18 (z9 (z3 z86 (z0 (z31 z138 (z27 (.S 6 5 0xba721)
  z69)) z23)) (z7 z47 z93)) (z9 (z7 z246 (z6 z94 (z4 z83 (z1 (z3 z86 (z0 (z31 z138 (z27 z190 z69)) z23)) (z5 (z3 z86 (z8 (z11 z155 z337) z383)) (z2 z246
  z55)))))) (z7 (z3 (z0 (z31 z264 (z27 z262 z69)) (z8 z111 z344)) (z0 (z10 z45 z176) z23)) z93))) (z18 z47 z106))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case74 : Valid 0x2010004001800c10c04901c40d2206 0x7c03c00f00b80640326e33b29e28f285f8 := ⟨t74, by decide +kernel⟩

def t75 : Tree 13 :=
  (z17 z64 (z15 z153 (z22 z37 (z12 z659 (z29 z14 (z21 z85 (z20 z152 (z32 z56 (z16 z571 (z71 z151 (z62 z245 (z72 z125 (z58 z572 (z28 z133 (z26 (z18 (z9 (z4
  z83 (z1 (z3 z86 (z0 z315 z23)) z35)) (z7 z47 z93)) (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35)) (z7 (z4 (z1 (z3 z114 (z0 z318 z23)) (z5 z70
  z384)) (z1 z167 z35)) z93))) (z18 z47 z106))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case75 : Valid 0x10004001800c10c04901c40d2006 0x3e00f00b80640322e31b28e287283f8 := ⟨t75, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t76 : Tree 13 :=
  (z57 (z24 z89 (z25 z175 (z33 z13 (z19 z13 (z38 (z17 z64 (z15 z153 (z22 z37 (z12 z37 (z29 z160 (z21 z85 (z20 z152 (z32 z56 (z16 z56 (z43 z320 (z28 z133
  (z26 (z18 (z9 (z3 z86 (z0 (z31 z138 (z27 (.S 6 5 0xba721) z69)) z23)) (z7 z47 (z4 z13 (z1 z411 (z3 (z8 z111 (z31 z264 (z27 (z53 z115 z464) z69))) (z0 z47
  z23)))))) (z9 (z7 (z2 z75 (z3 z86 (z0 (z10 z45 z127) z23))) (z6 z94 (z1 (z2 z75 (z3 z86 (z0 (z11 z66 z341) z23))) (z2 z75 (.H 2911566289756))))) (z7 (z2
  z75 (z3 (z0 (z10 z45 z127) (z8 z111 z344)) (z0 (z10 z45 z127) z23))) (z6 (z3 (z31 z264 (z53 (z87 z196 (.H 3295934468036)) (.H 204886847886))) (z8 (z10
  z102 z460) z383)) (z1 z13 (z5 z13 z452)))))) (z18 z47 z106))))))))))))) (z17 z64 (z15 z153 (z22 z37 (z12 z37 (z29 z14 (z28 z133 (z26 (z18 (z9 (z4 z83 (z1
  (z3 z86 (z0 z315 z23)) z35)) (z7 z47 (z4 (z5 z70 (z3 z114 (z0 (z8 z39 z345) z23))) (z1 z47 z35)))) (z4 (z1 (z5 z70 (z3 z114 (z0 (z11 z66 (.H
  3109959588784)) z23))) (z5 z70 z384)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35))) (z18 z47 z106))))))))))))) (z24 z89 (z25 z175 (z33 z13 (z19 z13 (z38 z13
  (z28 z133 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z382) z35))) (z7 z47 z93)) (z9 (z7 (z6 z94 (z4 z83 (z1 (z2 z46 (.H 2911566286192)) z35))) (z6 z94
  z178)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93))) (z18 z47 z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case76 : Valid 0x4001800c00c04901c40d2006 0x1e00b80640321e30b286283280f8 := ⟨t76, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t77 : Tree 13 :=
  (z59 z301 (z101 (z50 z157 (z44 z279 (z49 z30 (z34 z246 (z57 (z24 z89 (z25 z175 (z33 z40 (z19 z412 (z38 z171 (z17 z64 (z15 z153 (z22 z51 (z12 z515 (z29
  z260 (z21 z85 (z20 z152 (z32 z65 (z16 z574 (z43 z313 (z71 z151 (z62 z245 (z72 z144 (z58 z575 (z28 z133 (z26 (z6 z126 (z4 (z5 z70 z179) (z1 (z3 z14 (z0
  (z11 z66 z109) z23)) z35))) (z18 z47 (z9 z30 (z7 z261 (z6 z126 (z4 (z1 (z5 (z2 (z3 (z11 z90 (z31 z141 (z27 (z97 z177 z342) z69))) (z0 z167 z23)) z414)
  z179) (z5 (z3 (z0 z565 (z11 z90 z296)) (z8 (z11 z155 z229) z465)) z576)) (z1 z261 z35))))))))))))))))))))))))))) (z24 z89 (z25 z175 (z33 z40 (z19 z412
  (z38 z13 (z17 z64 (z15 z153 (z22 z51 (z12 z515 (z29 z37 (z21 z85 (z20 z152 (z32 z65 (z16 z574 (z71 z151 (z62 z245 (z72 z144 (z58 z575 (z28 z133 (z26 (z9
  (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35)) (z7 (z4 z517 (z1 (z2 z46 z91) z35)) z93)) (z18 z47 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253)
  z23))) (z1 z172 z35)) (z6 (z4 (z1 z13 (z2 z61 z247)) (z5 (z2 z120 z195) z415)) (.H 2689870648256))) (z7 z47 z93)))))))))))))))))))))))))))) (z50 z157 (z44
  z279 (z49 z30 (z34 z246 (z57 z30 (z24 z89 (z25 z175 (z33 z40 (z19 z412 (z38 z40 (z17 z64 (z15 z153 (z22 z51 (z12 z515 (z21 z85 (z20 z152 (z32 z65 (z16
  z574 (z71 z151 (z62 z245 (z72 z144 (z58 z575 (z28 z133 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z265) z35))) (z7 z172 z93)) (z9 (z7 z30 (z6 z94 z385))
  (z7 (z4 z517 (z1 z569 z35)) z93))) (z18 z47 z122)))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case77 : Valid 0x1800c00c00901c40d2006 0x700640320630728228128078 := ⟨t77, by decide +kernel⟩

def t78 : Tree 13 :=
  z406
theorem case78 : Valid 0x7000c04c02901c4052006 0x803202301280280a8038 := ⟨t78, by decide +kernel⟩

def t79 : Tree 13 :=
  z189
theorem case79 : Valid 0x3400c00c02901c4052046 0x4803206301280280a8038 := ⟨t79, by decide +kernel⟩

def t80 : Tree 13 :=
  z335
theorem case80 : Valid 0x2003000c00c02903c4052006 0x4c03206301280280a8078 := ⟨t80, by decide +kernel⟩

def t81 : Tree 13 :=
  z206
theorem case81 : Valid 0x5003000c00c06901c4152006 0x2004c03206301282280a8078 := ⟨t81, by decide +kernel⟩

def t82 : Tree 13 :=
  z257
theorem case82 : Valid 0x9803000c08c02901c4152086 0x6004c03206305282280a8078 := ⟨t82, by decide +kernel⟩

def t83 : Tree 13 :=
  z157
theorem case83 : Valid 0x4009003000c08c02905c4152006 0x6804c03206305282280a80f8 := ⟨t83, by decide +kernel⟩

def t84 : Tree 13 :=
  z378
theorem case84 : Valid 0x2009003000c08c02901c4352006 0x4006804c03206305286280a80f8 := ⟨t84, by decide +kernel⟩

def t85 : Tree 13 :=
  z214
theorem case85 : Valid 0x18009003000c18c0a901c4152006 0x6006804c03206305286282a80f8 := ⟨t85, by decide +kernel⟩

def t86 : Tree 13 :=
  z89
theorem case86 : Valid 0x8009009003000c08c0a909c4152106 0x16006804c03216305286282a80f8 := ⟨t86, by decide +kernel⟩

def t87 : Tree 13 :=
  z213
theorem case87 : Valid 0x4009009003000c08c0a901c4552106 0x8016006804c0321630528e282a80f8 := ⟨t87, by decide +kernel⟩

def t88 : Tree 13 :=
  (.S 3 5 0x98641)
theorem case88 : Valid 0x10009009003000c08c1a901c4152106 0xc016006804c0321630528e286a80f8 := ⟨t88, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t89 : Tree 13 :=
  (z17 z64 (z15 z145 (z22 z321 (z12 (.S 4 5 0xa9732) (z29 z160 (z21 z85 (z20 z148 (z32 z280 (z16 z466 (z43 z320 (z71 z151 (z62 z232 (z72 z346 (z58 z518
  (z108 (.S 0 5 0xc9821) (z28 z48 (z26 z119 (z18 (z3 (z0 (z31 (.B 5 12 (.S 5 5 0xcba21) (.B 6 12 (.S 6 5 0xca732) z347)) (z27 z209 z98)) (z31 (z27 z76 (z137
  z467 (.G 5 0xba640))) (z27 (z53 z115 z187) z98))) (z0 (z8 z39 z103) z54)) (z9 z577 (z7 z150 (z6 (.P 0xcba6587931402 0xcba5769824031) (z4 (.P
  0xcba6859720413 0xcba6859720413) (z1 (.P 0xcba7596842301 0xcba7596842301) (z5 z156 (z2 z75 (z3 (z0 (z8 (z10 (z11 (z31 (z27 (.B 5 12 (.S 5 5 0xcba21) (.B 6
  12 (.S 6 5 0xcba32) z347)) (z53 (.P 0xcba8695702143 0xcba7958610324) (z87 (z97 z578 (.G 5 0xb9732)) z468))) (z27 z162 z98)) (z31 (z53 (.B 5 12 (.S 5 5
  0xcba21) (.B 7 12 (.S 7 5 0xcba41) (.G 5 0xc7530))) (z137 z467 (.H 1044980990390))) (z27 z162 z98))) (z11 z222 z135)) (z10 z577 (z31 (z27 (z53 z76 (z87
  (.P 0xcab7958610324 0xcab8695702143) z579)) (z53 (z87 (z97 (.P 0xcab6587931402 0xcab5769824031) (z137 z467 (.H 625613872616))) z468) (z137 z467 (.G 5
  0xba730)))) (z27 z162 z98)))) (z8 z222 (z10 (z11 (.P 0xcba5769824031 0xcba6587931402) z216) z180))) (z0 z577 z54)))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case89 : Valid 0x22009009003000c28c0a901c4152306 0x1c016006804c0321631528e286a80f8 := ⟨t89, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t90 : Tree 13 :=
  (z17 z64 (z15 z145 (z22 z321 (z12 (.S 4 5 0xa9732) (z29 (z21 z85 (z20 z148 (z32 z280 (z16 z466 (z43 z348 (z62 z232 (z72 z346 (z58 z518 (z108 (.S 0 5
  0xca821) (z28 z48 (z26 z119 (z18 (z7 z150 (z4 (z0 (z31 (.B 5 12 (.S 5 5 0xcb921) (.B 6 12 (.S 6 5 0xca732) z347)) (z27 z209 z98)) (z10 z192 z180)) (z5
  z156 z116))) (z9 z266 (z7 z150 (z4 (z1 (z5 z156 (z0 (z8 (z11 z66 (z31 (z53 (z97 z322 (z137 z416 (.G 5 0xba921))) (z97 z322 (.G 5 0xb9730))) (z27 z223
  z98))) (z11 z66 z216)) (z10 z192 z180))) (z5 z156 (z2 (z3 (z0 z266 (z10 z192 z180)) (z0 (z8 (z10 z192 (z31 (z27 (.B 5 12 (.S 5 5 0xcb921) (.B 6 12 (.S 6 5
  0xcba32) z347)) (z97 z322 z580)) (z27 z266 z98))) (z10 z192 (z31 (z27 (z97 z322 (z137 z386 (.H 1045015002290))) (z97 z322 z580)) (z87 (z97 z317 (.H
  205049153060)) (.H 3341344751896))))) (z10 z192 z180))) (z3 (z0 z266 (z10 z192 z180)) (z0 (z8 z266 (z10 z192 (z31 (z27 (z97 z322 (z137 z386 (.H
  625613872616))) (z97 z322 z580)) (z27 z266 z98)))) (z10 z192 z180)))))) (z5 z156 z116)))))))))))))))) (z21 z85 (z20 z148 (z32 z280 (z16 z466 (z43 z76 (z28
  z48 (z26 z119 (z18 (z4 (z3 (z31 z141 (z27 (z53 z115 z187) z98)) (z0 (z8 z39 z103) z54)) (z5 z156 z116)) (z4 (z1 (z5 z156 (z3 (z31 z141 (z27 (z97 z177 (.H
  205049153060)) z98)) (z0 (z11 z66 (.H 205015140836)) z54))) (z5 z156 (z3 (z0 (z11 z90 (z31 z141 (z27 (z137 z386 (.H 3331613251874)) z98))) (z11 z90 (.H
  3112392516196))) (z0 (z31 z76 (z27 (z137 z386 (.G 5 0xba530)) z98)) z54)))) (z5 z156 z116)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case90 : Valid 0x20009009003000c28c0a901c4152106 0x1e016006804c0321631528e286a82f8 := ⟨t90, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t91 : Tree 13 :=
  (z38 z162 (z17 z64 (z15 z145 (z22 z321 (z12 z14 (z29 z266 (z21 z85 (z20 z148 (z32 z280 (z16 z78 (z43 z660 (z62 z232 (z72 z346 (z58 z202 (z108 z661 (z28
  z48 (z26 z119 (z18 (z4 (z1 (z3 (z31 z141 (z27 z267 z98)) (z0 z188 z54)) (z3 (z0 z14 (z11 z90 z281)) (z0 (z8 z39 z103) z54))) (z1 (z5 z36 z116) z77)) (z9
  z162 (z7 z150 (z6 (z4 (z1 (z5 (z2 z120 (z3 (z0 (z31 z141 (z27 z223 z98)) (z11 z90 z417)) (z8 (.S 7 5 0xa9841) z103))) (z2 z162 (z3 (z0 (z8 z14 (z11 z90
  z418)) (z8 (z10 z102 z180) (z11 z90 z418))) (z0 z162 z54)))) (z5 (z2 z120 z146) (z3 (z0 z14 (z8 z14 z519)) (z0 (z8 (z31 z76 (z27 z520 z98)) z103) z54))))
  (z1 z162 z77)) (z4 (z1 (z5 (z2 (z3 (z11 z90 (z31 z141 (z27 (z97 z177 z342) z98))) (z0 z162 z54)) (z3 (z0 (z31 z141 (z27 z223 z98)) (z11 z90 z417)) (z0
  (z31 z76 (z27 z223 z98)) z54))) (z2 z162 (z3 (z0 (z8 z14 (z10 z266 z581)) (z11 z90 z417)) (z0 z162 z54)))) (z5 (z3 (z0 z14 (z11 z90 z281)) (z8 (z11 z155
  z521) z103)) (z3 (z0 z14 (z8 z14 z519)) (z0 (z8 (z31 z76 (z27 z520 z98)) z103) z54)))) (z1 z162 z77)))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case91 : Valid 0x9009003000c08c0a901c4152106 0x3c016006804c0323631528e286a80f8 := ⟨t91, by decide +kernel⟩

def t92 : Tree 13 :=
  z89
theorem case92 : Valid 0x8008009003000c08c0a909c4152006 0x17006804c03216305286282a81f8 := ⟨t92, by decide +kernel⟩

def t93 : Tree 13 :=
  z213
theorem case93 : Valid 0x4008009003000c08c0a901c4552006 0x8017006804c0321630528e282a81f8 := ⟨t93, by decide +kernel⟩

def t94 : Tree 13 :=
  (.S 3 5 0x98641)
theorem case94 : Valid 0x10008009003000c08c1a901c4152006 0xc017006804c0321630528e286a81f8 := ⟨t94, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t95 : Tree 13 :=
  (z38 z222 (z17 z64 (z15 z145 (z22 z321 (z12 (.S 4 5 0xa9732) (z29 (z21 z85 (z20 z148 (z32 z280 (z16 z466 (z43 (z71 z151 (z62 z232 (z72 z346 (z58 z518
  (z108 z323 (z28 z48 (z26 z119 (z9 (z4 (z3 z99 (z0 (z137 z231 (.B 5 12 (.S 5 5 0xc9821) (.B 6 12 (.B 10 12 (.T 6 10 12) (.H 3550784071148)) z347))) (z27
  z76 (z137 z231 z282)))) (z5 z156 z116)) (z7 z150 z79))))))))) (z72 z346 (z58 z518 (z108 z662 (z28 z48 (z26 z119 (z9 (z7 z150 (z4 (z3 z99 (z0 (z31 z166
  (z27 (.B 5 12 (.S 5 5 0xc9821) (.B 6 12 (.S 6 5 0xcba32) z347)) z98)) (z10 (z31 z166 (z87 (z137 (.T 8 10 11) (.B 5 12 (.S 5 5 0xc9821) (.B 8 12 (.B 10 12
  (.T 8 10 12) (.H 3549393561932)) (.H 205081473714)))) (.H 205047461490))) z180))) (z5 z156 z116))) (z7 z150 z79)))))))))))) (z32 z280 (z16 z466 (z43 z76
  (z28 z48 (z26 z119 (z9 (z4 (z3 z99 (z0 (z31 z166 (z27 (z137 z386 (.G 5 0xba530)) z98)) z54)) (z5 z156 z116)) (z7 z150 z79)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case95 : Valid 0x20008009003000c28c0a901c4152006 0x1c017006804c0321631528e286a81f8 := ⟨t95, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t96 : Tree 13 :=
  (z38 (z17 z64 (z15 z145 (z22 z321 (z12 z14 (z29 (z21 z85 (z20 z148 (z32 z280 (z16 z78 (z43 z142 (z28 z48 (z9 (z7 z150 (z4 (z1 (z2 z61 (z0 (z31 z166 (z27
  z223 z98)) (z11 z95 z417))) (z2 z61 z146)) (z1 (z11 z95 (z31 (z27 (z97 z177 z462) (z87 z297 z456)) (z27 (z97 z177 z462) z98))) (z0 z14 (z11 z95 z139)))))
  (z7 z150 z79)))))))) (z21 z85 (z20 z148 (z32 z280 (z16 z78 (z43 z76 (z28 z48 (z9 (z7 z150 (z4 (z1 (z3 z99 (z0 (z31 z166 (z27 z223 z98)) z54)) (z2 z61
  z146)) (z1 (z3 (z0 (z31 z191 (z27 z223 z98)) (z10 z113 z338)) (z0 (z31 z76 (z27 z223 z98)) z54)) (z2 (z3 (z0 (z10 z113 (z31 z191 (z27 (z137 z386 (.H
  3319372851952)) z98))) (z10 z113 z338)) (z10 (z11 z158 (z31 z76 (z87 (z97 z317 z522) (.H 205047461490)))) (.H 205013449266))) z146)))) (z7 z150
  z79))))))))))))) (z17 z64 (z15 z145 (z22 z321 (z12 z14 (z29 z14 (z28 z48 (z9 (z7 z150 (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 (.H 3120979549360)) z54))) (z2
  z61 z300)) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77))) (z7 z150 z79)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case96 : Valid 0x8009003000c08c0a901c4152006 0x3c017006804c0323631528e286a81f8 := ⟨t96, by decide +kernel⟩

def t97 : Tree 13 :=
  z128
theorem case97 : Valid 0x10009003000c18c02901c4152006 0xe006804c0320630d286282a80f8 := ⟨t97, by decide +kernel⟩

def t98 : Tree 13 :=
  z89
theorem case98 : Valid 0x8001009003000c08c02909c4152106 0x1e006804c0321630d286282a80f8 := ⟨t98, by decide +kernel⟩

def t99 : Tree 13 :=
  z213
theorem case99 : Valid 0x4001009003000c08c02901c4552106 0x801e006804c0321630d28e282a80f8 := ⟨t99, by decide +kernel⟩

def t100 : Tree 13 :=
  z13
theorem case100 : Valid 0x10001009003000c08c12901c4152106 0xc01e006804c0321630d28e286a80f8 := ⟨t100, by decide +kernel⟩

def t101 : Tree 13 :=
  z222
theorem case101 : Valid 0x20001009003000c28c02901c4152106 0x1c01e006804c0321631d28e286a80f8 := ⟨t101, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t102 : Tree 13 :=
  (z17 z64 (z15 z145 (z22 z37 (z12 z387 (z29 z160 (z21 z85 (z20 z148 (z32 z56 (z16 z419 (z43 z320 (z71 z151 (z62 z232 (z72 z125 (z58 z420 (z28 z48 (z26 z119
  (z18 (z9 (z7 (z6 z80 (z5 (z3 (z8 (.S 7 5 0xa9641) (z10 z113 z388)) (z0 z248 z54)) (z2 z75 z197))) (z6 z128 (z1 (z5 z36 (z2 z75 z197)) (z2 z75 z146)))) (z7
  (z3 (z0 z248 (z31 (z27 z469 (z137 z467 (.G 5 0xba640))) (z27 z469 z98))) (z0 z248 z54)) (z1 z13 (z2 z75 z146)))) (z9 (z7 (z2 z75 (z3 (z10 z113 z127) (z0
  (z10 z45 z127) z54))) (z1 (z2 z75 (z3 (z10 z113 z127) (z0 (z11 z66 z341) z54))) (z2 z75 z146))) (z7 (z6 (z1 (z2 z75 (z0 z349 (z8 (z10 z102 z127) (z31 (z27
  (.S 6 5 0xb9832) (z53 z76 z582)) (z27 (.S 6 5 0xb9832) z98))))) (z5 z128 (z2 z75 (z0 (z10 z45 z127) (z8 z128 (z31 (z27 z76 (z53 z583 z582)) (z27 (z87 z194
  (.H 3330316835180)) z98))))))) (z4 z13 (z1 (z5 z13 (z2 z75 z197)) (z5 (z2 z75 (z0 (z10 z45 z127) (z8 z222 (z31 (z27 z76 (z53 (.P 0xcab8967534120
  0xcab8967534120) z582)) (z27 (z87 z194 (.H 3330316835180)) z98))))) (z2 z75 z197))))) (z1 z13 (z2 z75 z146)))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case102 : Valid 0x2001009003000c08c02901c4152306 0x3c01e006804c0323631d28e286a80f8 := ⟨t102, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t103 : Tree 13 :=
  (z17 z64 (z15 z145 (z22 z37 (z12 z387 (z29 z14 (z21 z85 (z20 z148 (z32 z56 (z16 z419 (z43 z78 (z71 z151 (z62 z232 (z72 z125 (z58 z420 (z28 z48 (z26 z119
  (z18 (z4 (z1 (z3 (z31 z141 (z27 z267 z98)) (z0 z188 z54)) (z3 (z0 z14 (z11 z90 z281)) (z0 (z8 z39 z103) z54))) (z1 (z5 z36 z116) z77)) (z9 (z7 (z4 (z2 z61
  (z3 z99 (z0 (z10 z45 z127) z54))) (z1 (z3 z14 (z0 z349 z54)) z77)) (z6 z128 (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 z341) z54))) (z2 z61 z146)) (z1 (z3 z584
  (z0 (z11 z66 z109) z54)) z77)))) (z7 (z4 (z1 (z2 z46 (z3 (z11 z90 z341) (z0 z349 z54))) (z5 (z3 (z0 z14 (z11 z90 z281)) (z8 (z11 z155 z521) z103)) (z3 (z0
  z14 (z8 z14 z519)) (z0 (z31 z76 (z27 z523 z98)) z54)))) (z1 (z3 z14 (z0 z349 z54)) z77)) (z6 z128 (z4 (z1 (z5 (z3 (z11 z90 (z31 z141 (z27 (z97 z177 z342)
  z98))) (z0 (z31 z583 (z27 z223 z98)) z54)) (z3 (z31 z141 (z27 (z97 z177 (.H 205049153060)) z98)) (z0 (z11 z66 (.H 205015140836)) z54))) (z5 z128 (z2 (z3
  (z0 z14 (z8 z584 z519)) (z10 (z11 z158 (.H 205015140836)) (z31 z583 (z27 (z53 (z87 z76 (.H 3340014310340)) z187) z98)))) z146))) (z1 (z3 z14 (z0 (z11 z66
  z109) z54)) z77))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case103 : Valid 0x1009003000c08c02901c4152106 0x3e01e006804c0323631d28e286a82f8 := ⟨t103, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t104 : Tree 13 :=
  (z24 z89 (z25 z213 (z33 z13 (z19 z222 (z38 z13 (z17 z64 (z15 z145 (z22 z37 (z12 z387 (z29 z37 (z21 z85 (z20 z148 (z32 z56 (z16 z419 (z71 z151 (z62 z232
  (z72 z125 (z58 z420 (z28 z48 (z26 z119 (z18 (z9 (z7 (z4 (z3 z99 (z0 z248 z54)) (z1 z350 z77)) (z4 (z1 z13 (z2 z61 z300)) (z1 (z5 z36 z116) z77))) (z7 (z6
  z80 z154) z79)) (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253) z54))) (z1 (z3 z14 (z0 z349 z54)) z77)) (z6 z128 (z4 (z1 z13 (z5 z222 (.H 2924985161956)))
  (z1 (z3 z584 (z0 (z11 z66 z109) z54)) z77)))) (z7 (z4 z13 (z1 (z2 z46 z91) z77)) z79)))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case104 : Valid 0x9003000c08c02901c4152006 0x1f006804c0321630d286282a81f8 := ⟨t104, by decide +kernel⟩

def t105 : Tree 13 :=
  z257
theorem case105 : Valid 0x1803000c00c02901c4152086 0xe004c0320e305282280a8078 := ⟨t105, by decide +kernel⟩

def t106 : Tree 13 :=
  z157
theorem case106 : Valid 0x4001003000c00c02905c4152006 0xe804c0320e305282280a80f8 := ⟨t106, by decide +kernel⟩

def t107 : Tree 13 :=
  z378
theorem case107 : Valid 0x2001003000c00c02901c4352006 0x400e804c0320e305286280a80f8 := ⟨t107, by decide +kernel⟩

def t108 : Tree 13 :=
  z214
theorem case108 : Valid 0x18001003000c10c0a901c4152006 0x600e804c0320e305286282a80f8 := ⟨t108, by decide +kernel⟩

def t109 : Tree 13 :=
  (.P 0xcba9758610324 0xcba9685702143)
theorem case109 : Valid 0x9001003000c00c0a901c4152106 0x1600e804c0321e305286282a80f8 := ⟨t109, by decide +kernel⟩

def t110 : Tree 13 :=
  z89
theorem case110 : Valid 0x8008001003000c00c0a909c4152006 0x1700e804c0321e305286282a81f8 := ⟨t110, by decide +kernel⟩

def t111 : Tree 13 :=
  z213
theorem case111 : Valid 0x4008001003000c00c0a901c4552006 0x801700e804c0321e30528e282a81f8 := ⟨t111, by decide +kernel⟩

def t112 : Tree 13 :=
  (.S 3 5 0x98641)
theorem case112 : Valid 0x10008001003000c00c1a901c4152006 0xc01700e804c0321e30528e286a81f8 := ⟨t112, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t113 : Tree 13 :=
  (z38 (z17 z64 (z15 z145 (z22 z321 (z12 (z29 z663 (z21 z85 (z20 z148 (z32 z280 (z16 z407 (z43 (z62 z232 (z72 z346 (z58 (.S 4 5 0xca932) (z108 (.S 0 5
  0xcb921) (z28 z48 (z26 z119 (z18 (z9 (z7 z150 (z6 (z4 (z2 z61 (z3 z99 (z8 (z10 z102 (z11 z110 z135)) z103))) (z1 z585 (z5 (z2 z120 (z3 (z10 z113 (z11 z110
  z135)) (z8 (z10 z102 (z11 z110 z135)) z103))) (z2 z585 (z3 (z10 z113 (z11 z110 z135)) (z8 (z10 z102 (z11 z110 z135)) z103)))))) (.H 204911412594))) (z7
  z150 z79)) z106))))))) (z58 (.S 4 5 0xca932) (z108 z662 (z28 z48 (z26 z119 (z18 (z9 (z7 z150 (z31 (z27 (.B 5 12 (.S 5 5 0xcb821) (.B 6 12 (.S 6 5 0xcb732)
  z347)) (z87 z297 z456)) (z27 (z53 z115 z187) z98))) (z7 z150 z79)) z106))))))))))) (z29 z162 (z16 z76 (z43 z585 (z28 z48 (z26 z119 (z18 (z9 (z7 z150 (z3
  (z0 (z31 z191 (z27 z209 z98)) (z10 z113 z338)) (z0 (z8 z39 z103) z54))) (z7 z150 z79)) z106)))))))))) (z17 z64 (z15 z145 (z22 z321 (z12 (z29 z14 (z28 z48
  (z26 z119 (z9 (z7 z150 (z6 (z4 (z2 z61 (z3 z99 (z8 (z10 z102 (z11 z110 z135)) z103))) (z3 z14 (z11 z110 z109))) (.H 204911412594))) (z7 z150 z79))))) (z29
  (z20 z148 (z32 z280 (z16 z76 (z43 z520 (z62 z232 (z72 z346 (z58 z351 (z108 (.P 0xb9ca785601234 0xac9b785601234) (z28 z48 (z26 z119 (z18 (z9 (z7 z150 (z6
  (z4 (z31 z166 (z27 (z53 z115 z187) z98)) (z1 (z5 z36 z116) (z5 (z2 z120 (z3 z266 (z0 z266 (z8 (z10 z102 z180) (z10 (z31 (z27 (.B 5 12 (.S 5 5 0xcb821) (.B
  6 12 (.S 6 5 0xcb732) z347)) (z87 z297 z456)) (z27 z266 z98)) z180))))) z116))) (.H 204911412594))) (z7 z150 z79)) z106))))))))))) (z16 z76 (z43 z76 (z28
  z48 (z26 z119 (z18 (z9 (z7 z150 (z3 (z0 (z31 z191 (z27 z209 z98)) (z10 z113 z338)) (z0 (z8 z39 z103) z54))) (z7 z150 z79)) z106)))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case113 : Valid 0x20008001003000c20c0a901c4152006 0x1c01700e804c0321e31528e286a81f8 := ⟨t113, by decide +kernel⟩

def t114 : Tree 13 :=
  (z38 z162 (z15 z145 (z22 z321 (z12 z14 (z29 z266 (z20 z148 (z32 z280 (z16 z78 (z43 z660 (z62 z232 (z72 z346 (z58 z202 (z108 z661 (z28 z48 (z26 z119 (z18
  (z9 (z7 z150 (z4 (z1 (z3 z99 (z0 z188 z54)) (z2 z61 z300)) (z1 z162 z77))) (z7 z150 z79)) z106))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case114 : Valid 0x8001003000c00c0a901c4152006 0x3c01700e804c0323e31528e286a81f8 := ⟨t114, by decide +kernel⟩

def t115 : Tree 13 :=
  z89
theorem case115 : Valid 0x8011001003000c10c02909c4152106 0xe00e804c0320e30d286282a80f8 := ⟨t115, by decide +kernel⟩

def t116 : Tree 13 :=
  z213
theorem case116 : Valid 0x4011001003000c10c02901c4552106 0x800e00e804c0320e30d28e282a80f8 := ⟨t116, by decide +kernel⟩

def t117 : Tree 13 :=
  z13
theorem case117 : Valid 0x10011001003000c10c12901c4152106 0xc00e00e804c0320e30d28e286a80f8 := ⟨t117, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t118 : Tree 13 :=
  (z38 z586 (z17 z64 (z15 z145 (z22 z37 (z12 z421 (z29 (z21 z85 (z20 z148 (z32 z56 (z16 z352 (z43 z348 (z28 z48 (z26 z119 (z18 (z7 (z6 z80 (z5 (z2 z60 (z8
  (z10 z192 (z11 z155 z135)) (z10 z192 z388))) (z2 z60 z197))) (z6 (z1 (z0 z188 (z10 z192 (z27 z267 (z53 (z87 z196 z524) z233)))) (z2 z60 (z0 (z27 z209 (z53
  (z87 z196 z324) z233)) (z10 z192 z353)))) (z1 (z5 z36 (z2 z60 z197)) (z2 z60 (z0 (z8 z39 (z10 z192 z388)) (z10 z192 z353)))))) z106)))))))) (z21 z85 (z20
  z148 (z32 z56 (z16 z352 (z43 z76 (z28 z48 (z26 z119 (z18 (z7 (z4 (z3 (z31 z141 (z27 z469 z98)) (z0 z248 z54)) (z5 (z2 z60 (z0 z248 (z8 (z10 (z27 z469 (z53
  (z87 (.S 8 5 0xba640) (z97 z252 z508)) z233)) (z11 z155 z135)) z234))) z116)) (z6 (z4 (z1 (z2 z60 (z3 (z0 z188 (z8 (z10 z102 (z11 z90 z135)) z234)) (z0
  z188 z54))) (z2 z60 (z3 (z0 (z31 z141 (z27 z209 z98)) (z8 (z10 z102 z353) z234)) (z0 (z8 z39 z103) z54)))) (z1 (z5 z36 z116) (z2 z60 (z0 (z27 z209 (z53
  (z87 z196 z324) z233)) (z8 (z10 z102 z353) z234))))) (z4 (z1 (z5 z36 (z2 z60 z197)) (z2 z60 (z3 (z0 (z8 z39 (z11 z90 (.H 1044334757810))) (z11 z90 (.H
  3122192037426))) (z0 (z8 z39 z103) z54)))) (z1 (z5 z36 z116) (z5 (z2 z60 (z0 (z27 z209 (z53 (z97 z252 (.H 3320551327794)) z233)) (z8 (z11 z155 (.H
  3122192037426)) z234))) z116))))) z106))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case118 : Valid 0x20011001003000c30c02901c4152106 0x1c00e00e804c0320e31d28e286a80f8 := ⟨t118, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t119 : Tree 13 :=
  (z38 (z17 z64 (z15 z145 (z22 z37 (z12 z14 (z29 z160 (z21 z85 (z20 z148 (z32 z56 (z16 z78 (z43 z320 (z28 z48 (z26 z119 (z18 (z7 (z6 z80 (z1 z350 (z5 (z0
  z248 (z8 (z11 z155 z139) z234)) (z2 z75 z197)))) (z6 (z1 (z0 z188 (z8 (z10 z102 (z27 z267 (z53 (z87 z196 z524) z233))) z234)) (z2 z75 (z0 (z27 z209 (z53
  (z87 z196 z324) z233)) (z8 (z10 z102 z353) z234)))) (z1 (z5 z36 (z2 z75 z197)) (z5 (z0 (z27 z209 (z53 (z97 z252 (.G 5 0xb9641)) z233)) (z8 (z11 z155 z139)
  z234)) (z2 z75 z197))))) z106))))))))))))) (z17 z64 (z15 z145 (z22 z37 (z12 z14 (z29 z14 (z28 z48 (z26 z119 (z18 (z4 (z1 (z5 z36 (z3 (z11 z90 z587) (z0
  z188 z54))) (z3 (z0 z14 (z11 z90 z281)) (z0 (z8 z39 z103) z54))) (z1 (z5 z36 z116) z77)) z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case119 : Valid 0x11001003000c10c02901c4152106 0x3c00e00e804c0322e31d28e286a80f8 := ⟨t119, by decide +kernel⟩

def t120 : Tree 13 :=
  z89
theorem case120 : Valid 0x8010001003000c10c02909c4152006 0xf00e804c0320e30d286282a81f8 := ⟨t120, by decide +kernel⟩

def t121 : Tree 13 :=
  z213
theorem case121 : Valid 0x4010001003000c10c02901c4552006 0x800f00e804c0320e30d28e282a81f8 := ⟨t121, by decide +kernel⟩

def t122 : Tree 13 :=
  z13
theorem case122 : Valid 0x10010001003000c10c12901c4152006 0xc00f00e804c0320e30d28e286a81f8 := ⟨t122, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t123 : Tree 13 :=
  (z38 z13 (z17 z64 (z15 z145 (z22 z37 (z12 z421 (z29 (z21 z85 (z20 z148 (z32 z56 (z16 z352 (z43 (z28 z48 (z26 z119 (z18 (z9 (z7 (z0 z248 (z27 z469 (z137
  z231 z282))) (z6 (z4 (z1 z13 (z2 z60 (z3 z99 (z0 (z8 z39 (z27 z209 (z53 (z87 z196 z324) (z137 z231 z525)))) (z27 z76 (z137 z231 z282)))))) (z1 (z5 z36
  z116) (z2 z60 (z3 (z0 (z8 z39 (z27 z209 (z53 (z87 z196 z324) (z137 z231 z525)))) (z10 z113 z353)) (z0 (z8 z39 (z27 z209 (z53 (z87 z196 z324) (z137 z231
  z525)))) (z27 z76 (z137 z231 z282))))))) (z4 (z5 z13 (z2 z60 z354)) (z2 z60 (.H 204916882976))))) (z4 z13 (z2 z60 z91))) z106))) (z28 z48 (z26 z119 (z18
  (z9 (z2 z60 (z31 (z87 z297 (.H 3331545227426)) (z27 (z53 z115 z187) z98))) (z4 z13 (z2 z60 z91))) z106)))))))) (z28 z48 (z26 z119 (z18 (z9 (z2 z60 (z3
  (z10 z113 z340) (z0 (z8 z39 z103) z54))) (z4 z13 (z2 z60 z91))) z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case123 : Valid 0x20010001003000c30c02901c4152006 0x1c00f00e804c0320e31d28e286a81f8 := ⟨t123, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t124 : Tree 13 :=
  (z17 z64 (z15 z145 (z22 z37 (z12 z14 (z29 (z21 z85 (z20 z148 (z32 z56 (z16 z78 (z43 z142 (z28 z48 (z26 z119 (z18 (z9 (z7 (z1 z350 (z0 z248 (z11 z95
  z139))) (z6 (z4 (z1 (z5 z36 (z2 z61 (z8 (z10 z102 (z11 z95 z135)) (z11 z95 z216)))) (z0 (z31 z166 (z27 z209 z98)) (z11 z95 z139))) (z1 (z5 z36 (z0 z188
  (z8 (z10 z102 (z31 (z27 z267 (z87 z297 z524)) (z27 z267 z98))) (z11 z95 z216)))) (z0 z14 (z11 z95 z139)))) (z4 (z1 (z5 z36 (z2 z61 z197)) (z2 z61 (z0 (z8
  z39 (z11 z95 (.H 1044334757810))) (z11 z95 z139)))) (z1 (z5 z36 (z0 z188 (z8 (z27 z267 (z53 (z137 z416 z282) z233)) (z11 z95 z216)))) (z0 z14 (z11 z95
  z139)))))) (z7 (z6 z80 z154) (z6 (z1 (z5 z36 (z0 z188 (z8 (z10 z102 (z27 z267 (z53 (z87 z196 z524) z233))) (z11 z95 z216)))) (z5 (z2 z120 (z0 (z27 z209
  (z53 (z87 z196 z324) z233)) (z11 z95 z139))) (z0 (z8 z39 (z11 z95 z216)) (z11 z95 z139)))) z154))) z106)))))))) (z21 z85 (z20 z148 (z32 z56 (z16 z78 (z43
  z76 (z28 z48 (z26 z119 (z18 (z9 (z3 (z31 z191 (z27 (z53 z115 z187) z98)) (z0 (z8 z39 z103) z54)) (z7 (z6 z80 z154) (z6 (z1 (z0 z188 (z8 (z10 z102 (z27
  z267 (z53 (z87 z196 (.H 3340118746230)) z233))) z234)) (z5 (z2 z120 (z0 (z27 z209 (z53 (z87 z196 z324) z233)) (z8 (z10 z102 z353) z234))) (z2 (z0 (z8 z39
  (z10 (z11 z158 z216) (.H 204914994056))) (z8 (z10 z102 (z31 (z27 z76 (z53 (z87 z196 (.H 3340118746230)) z233)) (z27 (z53 z115 z187) z98))) z234)) (z0 (z27
  z209 (z53 (z87 z196 z324) z233)) (z8 (z10 z102 z353) z234))))) z154))) z106)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case124 : Valid 0x2010001003000c10c02901c4152206 0x3c00f00e804c0322e31d28e286a81f8 := ⟨t124, by decide +kernel⟩

def t125 : Tree 13 :=
  (z17 z64 (z15 z145 (z22 z37 (z12 z14 (z29 z14 (z28 z48 (z26 z119 (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 z103) z54)) (z1 (z5 z36 z116) z77)) (z7 (z6 z80 z154)
  (z6 (z4 (z1 (z5 z36 (z3 (z11 z90 z587) (z0 z188 z54))) (z5 (z2 z120 (z3 (z0 z14 (z8 (z10 z102 (.H 3130739495286)) z234)) (z0 (z8 z39 z103) z54))) (.H
  204911412918))) (z1 (z5 z36 z116) z77)) z154))) z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case125 : Valid 0x10001003000c10c02901c4152006 0x3e00f00e804c0322e31d28e286a83f8 := ⟨t125, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t126 : Tree 13 :=
  (z57 (z24 z89 (z25 z213 (z33 z13 (z19 z13 (z38 (z15 z145 (z12 z37 (z29 z160 (z28 z48 (z26 z119 (z18 (z9 (z7 (z1 z350 (z2 z75 (z3 (z0 z248 (z10 z113 z526))
  (z0 z248 z54)))) (z1 (z3 (z0 z188 (z10 z113 z180)) (z0 z188 z54)) (z2 z75 z146))) (z7 (z6 z80 (z1 z350 (z5 (z0 z248 (z8 (z11 z155 z139) z234)) (z2 z75
  z197)))) (z1 z13 (z2 z75 z146)))) z106)))))) (z17 z64 (z15 z145 (z22 z37 (z12 z37 (z29 z14 (z28 z48 (z26 z119 (z18 (z4 (z1 (z5 z36 (z3 (z11 z90 z587) (z0
  z188 z54))) (z3 (z0 z14 (z11 z90 z281)) (z0 (z8 z39 z103) z54))) (z1 (z5 z36 z116) z77)) z106))))))))))))) (z24 z89 (z25 z213 (z33 z13 (z19 z13 (z38 z13
  (z28 z48 (z26 z119 (z18 (z9 (z7 (z6 z80 (z4 (z2 z61 (.H 2910337881632)) (z1 z350 z77))) (z4 (z1 z13 (z2 z61 z300)) (z1 (z5 z36 z116) z77))) (z7 (z6 z80
  z154) z79)) z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case126 : Valid 0x1003000c00c02901c4152006 0x1e00e804c0321e30d286282a80f8 := ⟨t126, by decide +kernel⟩

def t127 : Tree 13 :=
  z355
theorem case127 : Valid 0x4003000c00c06901c4052006 0x3004c03206301282281a8078 := ⟨t127, by decide +kernel⟩

def t128 : Tree 13 :=
  z157
theorem case128 : Valid 0x4008803000c08c02905c4052086 0x7004c03206305282281a8078 := ⟨t128, by decide +kernel⟩

def t129 : Tree 13 :=
  z30
theorem case129 : Valid 0x2008803000c08c02901c4252086 0x4007004c03206305286281a8078 := ⟨t129, by decide +kernel⟩

def t130 : Tree 13 :=
  z162
theorem case130 : Valid 0x8008803000c08c0a901c4052086 0x6007004c03206305286283a8078 := ⟨t130, by decide +kernel⟩

def t131 : Tree 13 :=
  z664
theorem case131 : Valid 0x11008803000c18c02901c4052186 0xe007004c0320630d286283a8078 := ⟨t131, by decide +kernel⟩

def t132 : Tree 13 :=
  z89
theorem case132 : Valid 0x8010008803000c18c02909c4052086 0xf007004c0320630d286283a8178 := ⟨t132, by decide +kernel⟩

def t133 : Tree 13 :=
  z40
theorem case133 : Valid 0x4010008803000c18c02901c4452086 0x800f007004c0320630d28e283a8178 := ⟨t133, by decide +kernel⟩

def t134 : Tree 13 :=
  z389
theorem case134 : Valid 0x10010008803000c18c12901c4052086 0xc00f007004c0320630d28e287a8178 := ⟨t134, by decide +kernel⟩

def t135 : Tree 13 :=
  z470
theorem case135 : Valid 0x20010008803000c38c02901c4052086 0x1c00f007004c0320631d28e287a8178 := ⟨t135, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t136 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z325 (z12 z422 (z29 z263 (z21 z85 (z20 z65 (z32 z356 (z16 z527 (z43 z409 (z62 z144 (z72 z423 (z58 (.S 4 5 0xc8732) (z108 (.S 0 5
  0xc9721) (z28 z48 (z26 (z18 (z9 (z6 z104 (z5 z112 (z2 (z3 z86 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z54)) z55))) (z7 (z6 z104 (z1 z350 (z5 z112 (z2 (z3
  (z0 z248 (z8 z111 (z10 (z11 z158 z139) z118))) (z0 z248 z54)) z55)))) (z6 z104 (z4 z302 (z1 z302 (z5 z112 (z2 (z3 (z8 z111 (z10 (z11 z158 z159) z118)) (z0
  z302 z54)) z55))))))) (z9 (z7 (z3 z86 (z0 (z31 z138 (z27 z523 z98)) z54)) (z6 z104 (z1 (z3 z86 (z0 (z31 z138 (z27 z223 z98)) z54)) (z5 z112 z249)))) (z7
  (z6 z104 (z1 (z5 z112 (z2 z46 z55)) (z5 z112 (z3 (z0 (z8 z111 (z10 z45 z118)) (z8 z111 (.H 3133143973554))) (z0 (z10 z45 z176) z54))))) (z6 z104 (z1 (z5
  z112 (z3 (z0 (z8 z111 (z11 z66 z159)) (z8 z111 z588)) (z0 (z31 z76 (z27 z223 z98)) z54))) (z5 z112 z249)))))) (z18 z302 (z9 (z7 (z3 (z10 z113 (z31 z191
  (z27 (z87 z194 (.H 3342565188002)) z98))) (z0 (z31 z76 (z27 z523 z98)) z54)) (z6 z104 (z4 (z1 z302 (z5 z112 z249)) (z1 (z5 z112 (z3 (z0 (z10 z113 (z11 z66
  (.H 626222312540))) (z10 z113 (.H 3111138064626))) (z0 z302 z54))) (z5 z112 z249))))) (z7 (z6 z104 (z4 (z1 z302 (z5 z112 (z3 (z0 (z10 z45 (z11 z90 (.H
  626222312540))) (z11 z90 z139)) (z0 z302 z54)))) (z5 z112 z424))) (z6 z104 (z1 z302 (z5 z112 z249))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case136 : Valid 0x2010008803000c18c02901c4052286 0x3c00f007004c0322631d28e287a8178 := ⟨t136, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t137 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z325 (z12 z422 (z29 z14 (z21 z85 (z20 z65 (z32 z356 (z16 z527 (z43 z78 (z28 z48 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 z188 z54))
  z77)) (z6 z104 (z4 (z5 z70 (z2 (z3 z114 (z0 (z8 z39 (z10 (z11 z158 z159) z176)) z54)) z55)) (z1 (z3 z14 (z0 z188 z54)) z77)))) (z9 (z4 z83 (z1 (z3 z86 (z0
  (z11 z66 z109) z54)) z77)) (z7 (z4 (z3 z114 (z0 (z10 z45 z176) z54)) (z1 (z2 z46 z91) z77)) (z6 z104 (z4 (z1 (z3 z114 (z0 (z31 z207 (z27 z223 z98)) z54))
  (z5 z70 z249)) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77)))))) (z18 (z9 (z4 (z3 z99 (z0 (z31 z166 (z27 z209 z98)) z54)) (z1 (z3 z14 (z0 z188 z54)) z77))
  (z6 z104 (z4 (z1 (z3 (z31 z141 (z27 z267 z98)) (z0 z188 z54)) (z3 (z0 z14 (z11 z90 z281)) (z0 (z8 z39 z528) z54))) (z1 (z5 z36 z424) z77)))) (z9 (z7 (z4
  (z2 z61 (z3 z99 (z0 (z10 z45 z340) z54))) (z1 (z3 z14 (z0 z349 z54)) z77)) (z6 z104 (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 z513) z54))) (z2 z61 (.H
  2912778774258))) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77)))) (z7 (z4 (z1 (z2 z46 (z3 (z11 z90 z513) (z0 z349 z54))) (z3 (z0 z14 (z11 z90 z281)) (z0 (z10
  z45 z176) z54))) (z1 (z2 z46 z91) z77)) (z6 z104 (z4 (z1 (z3 (z11 z90 (z31 z141 (z27 (z97 z177 z342) z98))) (z0 (z31 z76 (z27 z223 z98)) z54)) (z5 (z3 (z0
  z14 (z11 z90 z281)) (z8 (z11 z155 z521) z528)) z249)) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case137 : Valid 0x10008803000c18c02901c4052086 0x3e00f007004c0322631d28e287a8378 := ⟨t137, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t138 : Tree 13 :=
  (z57 z355 (z24 z89 (z25 z40 (z33 z389 (z19 z13 (z38 z302 (z17 z64 (z15 z51 (z22 z325 (z12 z37 (z29 (.P 0xcb98a75601234 0xcb8a975601234) (z20 z65 (z32 z356
  (z16 z56 (z43 (.P 0xca98b75601234 0xc8ba975601234) (z62 z144 (z72 z423 (z58 z125 (z108 (.P 0xba98c75601234 0x8cba975601234) (z28 z48 (z26 (z9 (z4 z83 (z1
  (z3 z86 (z0 (z11 z66 z109) z54)) z77)) (z7 (z4 z13 (z1 (z2 z46 z91) z77)) z79)) (z18 z355 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253) z54))) (z1 z355
  z77)) (z6 (z4 (z1 z13 (z2 z61 z300)) (z1 (z5 (z2 z120 (.H 204979437042)) (z3 z14 (z0 (z8 (.P 0xcb89a75601234 0xcb89a75601234) z390) z54))) z77)) (z4 (z1
  z13 (z5 z13 z249)) (z1 (z3 z14 (z0 (.P 0xcb8a975601234 0xcb98a75601234) z54)) z77)))) (z7 z355 z79))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case138 : Valid 0x8803000c08c02901c4052086 0x1e007004c0321630d286283a8078 := ⟨t138, by decide +kernel⟩

def t139 : Tree 13 :=
  z157
theorem case139 : Valid 0x4008003000c08c02905c4052006 0x7804c03206305282281a80f8 := ⟨t139, by decide +kernel⟩

def t140 : Tree 13 :=
  z30
theorem case140 : Valid 0x2008003000c08c02901c4252006 0x4007804c03206305286281a80f8 := ⟨t140, by decide +kernel⟩

def t141 : Tree 13 :=
  z162
theorem case141 : Valid 0x8008003000c08c0a901c4052006 0x6007804c03206305286283a80f8 := ⟨t141, by decide +kernel⟩

def t142 : Tree 13 :=
  z30
theorem case142 : Valid 0x11008003000c18c02901c4052106 0xe007804c0320630d286283a80f8 := ⟨t142, by decide +kernel⟩

def t143 : Tree 13 :=
  z89
theorem case143 : Valid 0x8010008003000c18c02909c4052006 0xf007804c0320630d286283a81f8 := ⟨t143, by decide +kernel⟩

def t144 : Tree 13 :=
  z40
theorem case144 : Valid 0x4010008003000c18c02901c4452006 0x800f007804c0320630d28e283a81f8 := ⟨t144, by decide +kernel⟩

def t145 : Tree 13 :=
  z389
theorem case145 : Valid 0x10010008003000c18c12901c4052006 0xc00f007804c0320630d28e287a81f8 := ⟨t145, by decide +kernel⟩

def t146 : Tree 13 :=
  z470
theorem case146 : Valid 0x20010008003000c38c02901c4052006 0x1c00f007804c0320631d28e287a81f8 := ⟨t146, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t147 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z325 (z12 z422 (z29 (z21 z85 (z20 z65 (z32 z356 (z16 z527 (z43 z142 (z62 z144 (z72 z423 (z58 (.S 4 5 0xc8732) (z108 (.S 0 5
  0xca921) (z28 z48 (z26 (z18 (z6 z104 (z4 (z1 (z31 z207 (z27 z267 z98)) (z5 z70 (z0 (z8 z39 (z11 z95 z159)) (z11 z95 z139)))) (z1 (z31 (z53 z339 z529) (z27
  z267 z98)) (z0 z14 (z11 z95 z139))))) (z9 (z4 z83 (z1 (z11 z95 (z31 z138 (z27 (z97 z177 z462) z98))) (z0 z14 (z11 z95 z139)))) (z7 (z6 z104 (z4 (z1 z391
  (z5 z70 (z0 (z10 z45 (z11 z95 (.H 626222312540))) (z11 z95 z139)))) (z1 (z2 z46 (z3 z14 (z11 z95 z471))) (z0 z14 (z11 z95 z139))))) (z6 z104 (z4 (z1 z391
  (z5 z70 z249)) (z1 (z2 (z3 z391 (z0 z391 (z8 (z11 z95 (z31 (z53 z339 z529) (z27 z391 z98))) z588))) (z0 z391 (z8 z391 z588))) (z0 z14 (z11 z95
  z139)))))))) (z9 z30 (z6 z104 z154))))))))))))) (z21 z85 (z20 z65 (z32 z356 (z16 z527 (z43 z76 (z28 z48 (z26 (z18 (z9 (z6 z104 (z3 z86 (z0 (z8 z39 z357)
  z54))) (z6 z104 (z3 (z8 z111 z357) (z0 (z8 z39 (.H 205017029756)) z54)))) (z9 (z7 z30 (z6 z104 (z4 z83 (z1 (z3 z86 (z0 (z31 z138 (z27 z223 z98)) z54)) (z5
  (z3 z86 (z8 (z11 z155 (z31 z138 (z53 (z97 z252 z522) z529))) z357)) z249))))) (z7 (z6 z104 (z3 (z8 z111 z357) (z0 (z10 z45 z176) z54))) (z6 z104 (z4 (z1
  (z3 z114 (z0 (z31 z207 (z27 z223 z98)) z54)) (z5 z70 z249)) (z1 (z3 (z8 z111 z357) (z0 (z31 z76 (z27 z223 z98)) z54)) (z5 (z3 (z8 z111 z357) (z8 (z11 z155
  (z31 z76 (z53 (z97 z252 z522) (.H 205051041980)))) (.H 205017029756))) z249))))))) (z9 z30 (z6 z104 z154))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case147 : Valid 0x2010008003000c18c02901c4052206 0x3c00f007804c0322631d28e287a81f8 := ⟨t147, by decide +kernel⟩

def t148 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z325 (z12 z422 (z29 z14 (z28 z48 (z26 (z6 z104 (z4 (z5 z70 z224) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77))) (z9 z30 (z6 z104
  z154)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case148 : Valid 0x10008003000c18c02901c4052006 0x3e00f007804c0322631d28e287a83f8 := ⟨t148, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t149 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z389 (z19 z13 (z38 z665 (z17 z64 (z15 z51 (z22 z325 (z12 z37 (z29 (.P 0xcb97a85601234 0xcb8a795601234) (z21 z85 (z20 z65 (z32 z356
  (z16 z56 (z43 (.P 0xca97b85601234 0xc8ba795601234) (z62 z144 (z72 z423 (z58 z125 (z108 (.P 0xba97c85601234 0x8cba795601234) (z28 z48 (z26 (z18 (z4 (z5 z70
  (z3 z114 (z0 (z8 z39 z326) z54))) (z1 (z3 z14 (z0 z188 z54)) z77)) (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z54)) z77)) (z7 (z4 (z3 z114 (z0 (z31 z207
  (z27 z523 z98)) z54)) (z1 z162 z77)) (z6 (z4 (z5 z70 (z3 z114 (z8 (z10 z102 (z31 z207 (z53 (z87 z196 (.H 3340014310340)) (.H 3331511215202)))) z326))) (z1
  (z3 z14 (z0 (z11 z66 z109) z54)) z77)) (z4 (z1 (z5 z70 (z3 z114 (z0 (z11 z66 z589) z54))) (z5 z70 z249)) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77))))))
  (z18 (z4 (z1 (z5 z36 (z3 (z11 z90 z589) (z0 z188 z54))) (z3 (z0 z14 (z11 z90 z281)) (z0 (z8 z39 z103) z54))) (z1 (z5 z36 z116) z77)) (z9 z162 (z7 z162 (z6
  (z4 (z1 (z5 (z2 z120 (z3 (z8 (z10 z102 z127) (z11 z90 (.H 2912854749986))) (z8 (z10 z102 z127) z103))) (z2 z162 (z3 (z0 (z8 z14 z326) (z8 (z10 z102 z180)
  z326)) (z0 z162 z54)))) (z5 (z2 z120 z146) (z3 (z0 z14 (z8 z14 (.H 3130705483062))) (z0 (z8 (z31 z76 (z27 z520 z98)) z103) z54)))) (z1 z162 z77)) (z4 (z1
  (z5 (z2 (z3 (z11 z90 (z31 z141 (z27 (z97 z177 z342) z98))) (z0 z162 z54)) (z3 (z0 (z8 (z10 z14 z127) (z11 z90 (.H 625576080932))) (z11 z90 z417)) (z0 (z11
  z66 z341) z54))) (z2 z162 z55)) (z5 (z3 (z0 z14 (z11 z90 z281)) (z8 (z11 z155 z521) z103)) z249)) (z1 z162 z77)))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case149 : Valid 0x1008003000c08c02901c4052106 0x1e007804c0321630d286283a80f8 := ⟨t149, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t150 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z389 (z19 z13 (z38 z13 (z17 z64 (z15 z51 (z22 z325 (z12 z37 (z29 z37 (z28 z48 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z54))
  z77)) (z7 (z4 z13 (z1 (z2 z46 z91) z77)) z79)) (z18 (z9 (z7 (z6 z80 (z4 (z2 z61 z590) (z1 z350 z77))) (z4 (z1 z13 (z2 z61 z300)) (z1 (z5 z36 z116) z77)))
  (z7 (z6 z80 z154) z79)) (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253) z54))) (z1 (z3 z14 (z0 z349 z54)) z77)) (z6 (z4 (z1 z13 (z2 z61 z300)) (z5 (z2 z120
  (.H 204979437042)) z116)) (z4 (z1 z13 (z5 z13 (.H 2921326232118))) (z1 (z3 z14 (z0 (z11 z66 z109) z54)) z77)))) (z7 (z4 z13 (z1 (z2 z46 z91) z77))
  z79)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case150 : Valid 0x8003000c08c02901c4052006 0x1f007804c0321630d286283a81f8 := ⟨t150, by decide +kernel⟩

def t151 : Tree 13 :=
  (z101 z355 (z50 z157 (z44 z30 (z49 z162 (z34 z30 (z57 z162 (z24 z89 (z25 z40 (z33 z389 (z19 z40 (z38 z389 (z15 z51 (z22 z325 (z12 z51 (z29 z325 (z20 z65
  (z32 z356 (z16 z65 (z43 z356 (z62 z144 (z72 z423 (z58 z144 (z108 z423 (z28 z48 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z265) z77))) (z7 z355 z79)) (z9
  (z7 z30 (z6 z94 z178)) (z7 (z4 z13 (z1 z665 z77)) z79))) (z18 z355 z106))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case151 : Valid 0x3000c00c02901c4052006 0xf004c0320e305282281a8078 := ⟨t151, by decide +kernel⟩

def t152 : Tree 13 :=
  z406
theorem case152 : Valid 0x5000c04c00901c4052006 0x2803202303280280a8038 := ⟨t152, by decide +kernel⟩

def t153 : Tree 13 :=
  z189
theorem case153 : Valid 0x1400c00c00901c4052046 0x6803206303280280a8038 := ⟨t153, by decide +kernel⟩

def t154 : Tree 13 :=
  z335
theorem case154 : Valid 0x2001000c00c00903c4052006 0x6c03206303280280a8078 := ⟨t154, by decide +kernel⟩

def t155 : Tree 13 :=
  z206
theorem case155 : Valid 0x5001000c00c04901c4152006 0x2006c03206303282280a8078 := ⟨t155, by decide +kernel⟩

def t156 : Tree 13 :=
  z128
theorem case156 : Valid 0x9001000c08c00901c4152006 0x6006c03206307282280a8078 := ⟨t156, by decide +kernel⟩

def t157 : Tree 13 :=
  z257
theorem case157 : Valid 0x1801000c00c00901c4152086 0xe006c0320e307282280a8078 := ⟨t157, by decide +kernel⟩

def t158 : Tree 13 :=
  z157
theorem case158 : Valid 0x4001001000c00c00905c4152006 0xe806c0320e307282280a80f8 := ⟨t158, by decide +kernel⟩

def t159 : Tree 13 :=
  z378
theorem case159 : Valid 0x2001001000c00c00901c4352006 0x400e806c0320e307286280a80f8 := ⟨t159, by decide +kernel⟩

def t160 : Tree 13 :=
  z214
theorem case160 : Valid 0x18001001000c10c08901c4152006 0x600e806c0320e307286282a80f8 := ⟨t160, by decide +kernel⟩

def t161 : Tree 13 :=
  z89
theorem case161 : Valid 0x8009001001000c00c08909c4152106 0x1600e806c0321e307286282a80f8 := ⟨t161, by decide +kernel⟩

def t162 : Tree 13 :=
  z213
theorem case162 : Valid 0x4009001001000c00c08901c4552106 0x801600e806c0321e30728e282a80f8 := ⟨t162, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t163 : Tree 13 :=
  (z19 z235 (z38 (.P 0xcba7659842301 0xcba6598742301) (z17 z64 (z15 z145 (z22 (.S 3 5 0xa9841) (z12 (z29 z666 (z32 z530 (z43 (z72 (.S 3 5 0xc9841) (z108
  z472 (z28 z48 (z26 z119 (z18 (z4 (z3 (.B 5 12 (.S 5 5 0xca921) (.B 6 12 (.B 7 12 (.T 6 7 12) (.G 5 0xc7530)) (.G 5 0xc6530))) (z0 (z8 z39 z103) z23)) (z1
  (z5 z36 z193) z77)) z122))))) (z28 z48 (z26 z119 (z18 (z4 (z3 (z31 z141 (z27 (z53 z115 z187) z69)) (z0 (z8 z39 z103) z23)) (z1 (z5 z36 z193) z77))
  z122)))))) (z29 (z20 z148 (z32 z530 (z16 (.P 0xc7b65a9842301 0xca765b9842301) (z43 z348 (z28 z48 (z26 z119 (z18 (z9 (z4 (z31 z166 (z27 (z53 z115 z187)
  z69)) (z1 (z5 z36 z193) z77)) (z7 (z6 z80 (z4 (z1 (z5 z36 (z2 z303 (z3 (z10 z192 (z11 z90 z135)) (z0 (z8 z39 (z10 z192 z581)) (z8 (z27 (z53 z115 (z87 z194
  z531)) (z53 (z137 z416 z282) z532)) z358))))) (z31 (z27 (z53 z115 (z87 z194 z531)) (z97 z322 (.G 5 0xb9640))) (z27 (z53 z115 z187) z69))) (z1 (z5 z36
  z193) z77))) (z1 (z2 z303 (z0 (z10 z192 (z11 z66 z135)) (z10 z192 z180))) (z2 z303 z146)))) z122))))))) (z32 z530 (z43 z76 (z28 z48 (z26 z119 (z18 (z4 (z3
  (z31 z141 (z27 (z53 z115 z187) z69)) (z0 (z8 z39 z103) z23)) (z1 (z5 z36 z193) z77)) z122))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case163 : Valid 0x10009001001000c00c18901c4152106 0xc01600e806c0321e30728e286a80f8 := ⟨t163, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t164 : Tree 13 :=
  (z38 (.P 0xcba7659824031 0xcba6598731402) (z17 z64 (z15 z145 (z22 z14 (z12 (z29 z666 (z21 z85 (z20 z148 (z32 z78 (z16 z407 (z43 (z28 z48 (z26 z119 (z18
  (z7 (z6 z80 (z4 (z1 (z5 z36 (z2 z46 (z3 (z0 (z8 z39 (z10 z45 (.H 3134372368392))) (z8 (z11 z110 (z31 z141 (z27 (z53 z115 (z97 z177 (.G 5 0xb9732))) (z53
  (z87 (.T 0 8 11) (z137 z416 (.H 625647884516))) z591)))) z533)) (z0 (z8 z39 z103) z23)))) (z3 (z0 z14 (z11 z110 z296)) (z0 (z8 z39 z103) z23))) (z1 (z5
  z36 z116) z35))) (z1 (z5 z36 (z27 (z53 z115 (z97 z177 (.G 5 0xb9732))) (z87 (.T 0 8 11) z468))) (z3 (z0 z14 (z11 z110 z296)) (z0 (z8 z39 z103) z23))))
  z122))) (z28 z48 (z26 z119 (z18 (z4 (z3 (z31 z141 (z27 (z53 z115 z187) z69)) (z0 (z8 z39 z103) z23)) (z1 (z5 z36 z116) z35)) z122))))))))) (z29 (z21 z85
  (z20 z148 (z32 (.P 0xc9765ab842301 0xc67b5a9842301) (z16 z76 (z43 z348 (z28 z48 (z26 z119 (z18 (z9 (z4 (z31 z166 (z27 (z53 z115 z187) z69)) (z1 (z5 z36
  z116) z35)) (z7 (z6 z80 (z4 (z1 (z5 z36 (z2 z46 (z3 (z10 z192 (z11 z90 z135)) (z0 (z8 z39 (z11 z66 z216)) (z8 (z27 (z53 z115 (z87 z194 z531)) (z53 (z137
  z416 z282) z532)) z358))))) (z31 (z27 (z53 z115 (z87 z194 z531)) (z97 z322 (.G 5 0xb9630))) (z27 (z53 z115 z187) z69))) (z1 (z5 z36 z116) z35))) (z6 (z0
  (z8 z39 (z27 (z53 z115 (z137 z386 z525)) (z53 (z87 z196 z468) z532))) (z10 z192 z180)) z592))) z122)))))))) (z32 z78 (z43 z76 (z28 z48 (z26 z119 (z18 (z4
  (z3 (z31 z141 (z27 (z53 z115 z187) z69)) (z0 (z8 z39 z103) z23)) (z1 (z5 z36 z116) z35)) z122)))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case164 : Valid 0x20009001001000c20c08901c4152106 0x1c01600e806c0321e31728e286a80f8 := ⟨t164, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t165 : Tree 13 :=
  (z38 (z17 z64 (z15 z145 (z22 (.P 0xcb7659a842301 0xcb675a9842301) (z12 z14 (z29 z160 (z21 z85 (z20 z148 (z32 (.P 0xca7659b842301 0xc6b75a9842301) (z16 z78
  (z43 z320 (z28 z48 (z26 z119 (z18 (z9 (z3 (z31 z191 (z27 (z53 z115 z187) z69)) (z0 (z8 z39 z103) z23)) (z7 (z6 z80 (z0 (z8 z39 (z10 z45 (.H
  3086627218962))) (z31 (z27 z76 (.H 3340052296422)) (z27 (z53 z115 z187) z69)))) (z6 (z1 (z5 z36 (z0 (z8 z39 (z11 z66 z216)) (z8 (z10 z102 z180) z533)))
  (z2 z75 z146)) z592))) z122))))))))))))) (z17 z64 (z15 z145 (z22 z14 (z12 z14 (z29 z14 (z28 z48 (z26 z119 (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 z103) z23)) (z1
  (z5 z36 z116) z35)) (z7 (z6 z80 (z1 (z5 z36 (z2 z46 (.H 2888267928594))) (z3 (z0 z14 z254) (z0 (z8 z39 z103) z23)))) (z6 (z1 (z5 z36 (z0 (z8 z39 z534) (z8
  (z10 z102 z180) z533))) (z5 (z2 z120 z146) (.H 204879091940))) z592))) z122)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case165 : Valid 0x9001001000c00c08901c4152106 0x3c01600e806c0323e31728e286a80f8 := ⟨t165, by decide +kernel⟩

def t166 : Tree 13 :=
  z89
theorem case166 : Valid 0x8008001001000c00c08909c4152006 0x1700e806c0321e307286282a81f8 := ⟨t166, by decide +kernel⟩

def t167 : Tree 13 :=
  z213
theorem case167 : Valid 0x4008001001000c00c08901c4552006 0x801700e806c0321e30728e282a81f8 := ⟨t167, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t168 : Tree 13 :=
  (z19 z235 (z38 z13 (z17 z64 (z15 z145 (z22 (.S 3 5 0xa9841) (z12 (z29 z387 (z28 z48 (z26 z119 (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 z103) z23)) (z1 (z5 z36
  z193) z77)) (z7 (z6 z80 z198) z79)) z122)))) (z21 z85 (z20 z148 (z32 z530 (z16 z76 (z28 z48 (z26 z119 (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 (z2 z303 z535))
  (z5 (z3 z99 (z0 (z8 z39 (z10 z45 (z31 z166 (z27 (z53 z115 (z87 z194 z579)) (z53 (z97 z252 (.G 5 0xb9641)) z591))))) (z8 (z11 z155 z139) z358))) (.H
  204879290262))) (z1 (z5 z36 z193) z77))) (z4 (z1 z13 (z2 z303 z300)) (z1 (z5 z36 z193) z77))) (z7 (z6 z80 z198) z79)) z122)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case168 : Valid 0x10008001001000c00c18901c4152006 0xc01700e806c0321e30728e286a81f8 := ⟨t168, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t169 : Tree 13 :=
  (z38 z222 (z17 z64 (z15 z145 (z22 z14 (z12 (.P 0xcb8a967534120 0xcb98a67534120) (z29 (z21 z85 (z20 z148 (z32 z78 (z16 (.P 0xca8b967534120 0xc9b8a67534120)
  (z43 (z71 z151 (z62 z232 (z72 z202 (z58 (.P 0xba8c967534120 0x9cb8a67534120) (z28 z48 (z26 z119 (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 (z3 z99 (z0 (z8 z39
  (z11 z66 z216)) (z27 z76 (z137 z231 z282))))) (z5 (z2 z61 (z3 z99 (z0 (z8 z39 (z10 z45 (z31 z166 (z27 (z53 z115 (z87 z194 z579)) (z53 (z97 z252 (z137 z231
  (.H 625613872616))) z591))))) (z8 z222 z358)))) (.H 204879091940))) (z1 (z5 z36 z116) z35))) (z6 (z4 (z1 (z5 z36 (z3 z99 (z0 (z8 z39 (z11 z66 z216)) (z8
  z222 z358)))) (z5 z222 (.H 204879091940))) (z1 (z5 z36 z116) z35)) (.H 204879289938))) (z7 (z6 z80 z198) z79)) z122))))))) (z28 z48 (z26 z119 (z18 (z9 (z4
  (z31 z166 (z27 (z53 z115 z187) z69)) (z1 (z5 z36 z116) z35)) (z7 (z6 z80 z198) z79)) z122)))))))) (z28 z48 (z26 z119 (z18 (z9 (z4 (z3 z99 (z0 (z8 z39
  z103) z23)) (z1 (z5 z36 z116) z35)) (z7 (z6 z80 z198) z79)) z122)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case169 : Valid 0x20008001001000c20c08901c4152006 0x1c01700e806c0321e31728e286a81f8 := ⟨t169, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t170 : Tree 13 :=
  (z38 (z17 z64 (z15 z145 (z22 z14 (z12 z14 (z29 (z20 z148 (z32 z78 (z16 z78 (z43 z142 (z28 z48 (z26 z119 (z18 (z9 (z7 (z6 z80 (z4 (z31 z166 (z27 (z53 z115
  z187) z69)) (z1 (z5 z36 (z2 z46 (z3 z14 (z0 (z8 z39 (z10 z45 z581)) (z8 (z31 (z27 (z53 z115 (z87 z297 (.G 5 0xb8740))) (z53 (z137 z416 z282) z532)) (z27
  (z53 z115 z187) z69)) z358))))) (z0 z14 (z11 z95 z139))))) (z6 (z4 (z1 (z5 z36 (z3 z99 (z0 (z8 z39 (z11 z95 z216)) (z8 (z10 z102 z180) z358)))) (z2 z61
  z146)) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 (z11 z95 z216)) (z8 (z10 z102 z180) z358)))) (z5 (z2 z120 z146) z593))) (.H 204879289938))) (z7 (z6 z80 z198) z79))
  z122))))))) (z32 z78 (z43 z76 (z28 z48 (z26 z119 (z18 (z9 (z3 (z31 z191 (z27 (z53 z115 z187) z69)) (z0 (z8 z39 z103) z23)) (z7 (z6 z80 z198) z79))
  z122)))))))))) (z22 z14 (z29 z14 (z28 z48 (z26 z119 (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 z103) z23)) (z1 (z5 z36 z116) z35)) (z7 (z6 z80 z198) z79))
  z122))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case170 : Valid 0x8001001000c00c08901c4152006 0x3c01700e806c0323e31728e286a81f8 := ⟨t170, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t171 : Tree 13 :=
  (z34 z128 (z57 (z24 z89 (z25 z213 (z33 z13 (z19 z222 (z38 (z17 z64 (z15 z145 (z22 z37 (z12 z387 (z29 z160 (z21 z85 (z20 z148 (z32 z56 (z16 z419 (z71 z151
  (z62 z232 (z72 z125 (z58 z420 (z28 z48 (z26 z119 (z18 (z9 (z7 (z6 z80 (z1 (z5 z36 (z2 z75 z197)) (z2 z75 (z3 (z0 (z8 z39 (z10 z113 z388)) (z10 z113 z526))
  (z0 (z8 z39 z103) z23))))) (z6 z128 (z4 (z1 z13 (z2 z75 z146)) (z1 (z5 z36 (z2 z75 z197)) (z5 z128 z593))))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 (z2 z75
  z197)) (z5 (z0 (z8 z39 (z10 z45 z388)) (z8 z222 z533)) z593)))) (z6 z128 (.H 2502497306564)))) z122)))))))))))))))) (z17 z64 (z15 z145 (z22 z37 (z12 z387
  (z29 z14 (z21 z85 (z20 z148 (z32 z56 (z16 z419 (z71 z151 (z62 z232 (z72 z125 (z58 z420 (z28 z48 (z26 z119 (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 z103) z23)) (z1
  (z5 z36 z116) z35)) (z7 (z6 z80 (z1 (z5 z36 (z2 z46 z197)) (z3 (z0 z14 z254) (z0 (z8 z39 z103) z23)))) (z6 z128 (.H 2502497306564))))
  z122))))))))))))))))))))) (z24 z89 (z25 z213 (z33 z13 (z19 z222 (z38 z13 (z17 z64 (z15 z145 (z22 z37 (z12 z387 (z21 z85 (z20 z148 (z32 z56 (z16 z419 (z71
  z151 (z62 z232 (z72 z125 (z58 z420 (z28 z48 (z26 z119 (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 z265) (z2 z61 z392)) (z1 (z5 z36 z116) z35))) (z6 z128 (.H
  204879091616))) (z7 (z6 z80 z154) z93)) z122))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case171 : Valid 0x1001000c00c00901c4152006 0xe00e806c0320e30f286282a80f8 := ⟨t171, by decide +kernel⟩

def t172 : Tree 13 :=
  z259
theorem case172 : Valid 0xc001000c08c04901c4052006 0x3006c03206303282281a8078 := ⟨t172, by decide +kernel⟩

def t173 : Tree 13 :=
  z157
theorem case173 : Valid 0x4004801000c00c04905c4052086 0xb006c0320e303282281a8078 := ⟨t173, by decide +kernel⟩

def t174 : Tree 13 :=
  z30
theorem case174 : Valid 0x2004801000c00c04901c4252086 0x400b006c0320e303286281a8078 := ⟨t174, by decide +kernel⟩

def t175 : Tree 13 :=
  z214
theorem case175 : Valid 0x18004801000c10c0c901c4052086 0x600b006c0320e303286283a8078 := ⟨t175, by decide +kernel⟩

def t176 : Tree 13 :=
  z208
theorem case176 : Valid 0x9004801000c00c0c901c4052186 0x1600b006c0321e303286283a8078 := ⟨t176, by decide +kernel⟩

def t177 : Tree 13 :=
  z89
theorem case177 : Valid 0x8008004801000c00c0c909c4052086 0x1700b006c0321e303286283a8178 := ⟨t177, by decide +kernel⟩

def t178 : Tree 13 :=
  z40
theorem case178 : Valid 0x4008004801000c00c0c901c4452086 0x801700b006c0321e30328e283a8178 := ⟨t178, by decide +kernel⟩

def t179 : Tree 13 :=
  z448
theorem case179 : Valid 0x10008004801000c00c1c901c4052086 0xc01700b006c0321e30328e287a8178 := ⟨t179, by decide +kernel⟩

def t180 : Tree 13 :=
  z594
theorem case180 : Valid 0x22008004801000c20c0c901c4052286 0x1c01700b006c0321e31328e287a8178 := ⟨t180, by decide +kernel⟩

def t181 : Tree 13 :=
  z64
theorem case181 : Valid 0x10020008004801000c20c0c911c4052086 0x1e01700b006c0321e31328e287a8378 := ⟨t181, by decide +kernel⟩

def t182 : Tree 13 :=
  z51
theorem case182 : Valid 0x8020008004801000c20c0c901c4852086 0x1001e01700b006c0321e31329e287a8378 := ⟨t182, by decide +kernel⟩

def t183 : Tree 13 :=
  z251
theorem case183 : Valid 0x20020008004801000c20c2c901c4052086 0x1801e01700b006c0321e31329e28fa8378 := ⟨t183, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t184 : Tree 13 :=
  (z29 z667 (z21 z85 (z20 z65 (z32 z215 (z16 z407 (z43 z595 (z71 z151 (z62 z144 (z72 z380 (z108 z596 (z28 z48 (z26 (z18 (z9 (z4 z83 (z3 z86 (z11 z110
  z109))) (z7 (z6 z63 (z4 (z3 z114 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) z79)) (z9 z208 (z7 (z6 z63 (z4 (z1 (z5 z70 (z2 z46
  z55)) (z3 z114 (z11 z110 z229))) (z1 (z5 z208 (z2 z46 z55)) z35))) z79))) (z18 (z9 (z6 z63 (z4 (z1 (z5 z36 (z2 z61 z55)) (z3 z99 (z11 z110 z229))) (z3 z14
  (z11 z110 z109)))) (z7 (z6 z63 (z1 (z5 z36 (z2 z46 z55)) (z3 (z0 z14 (z11 z110 z296)) (z0 (z8 z39 (z10 z45 z118)) z23)))) z79)) (z9 z208 (z7 (z6 z63 (z4
  (z1 (z5 (z2 z46 (z3 (z8 (z31 z141 (z53 z314 z220)) (z11 z110 z451)) (z0 (z10 z45 (z11 z110 z135)) z23))) (z2 z46 z55)) (z3 (z0 z14 (z11 z110 z296)) (z11
  z110 z229))) (z1 (z5 z208 (z2 z46 z55)) z35))) z79)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case184 : Valid 0x40020008004801000c60c0c901c4052086 0x3801e01700b006c0321e33329e28fa8378 := ⟨t184, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t185 : Tree 13 :=
  (z29 z668 (z21 z85 (z20 z65 (z32 z215 (z16 z76 (z43 z595 (z71 z151 (z62 z144 (z72 z380 (z108 z596 (z28 z48 (z26 (z18 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66
  z109) z23)) z35)) (z7 (z6 z63 (z4 (z3 z114 (z0 (z10 z45 z298) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) z79)) (z9 z208 (z7 (z6 z63 (z4 (z3 z114 (z0 (z10 z45
  z298) z23)) (z1 (z5 z208 (z2 z46 z55)) z35))) z79))) (z18 (z9 (z7 (z6 z63 (z4 (z3 z99 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35)))
  (z6 z63 (z4 (z3 z99 (z0 (z8 z39 (z31 z166 (z27 (z53 z115 (.H 3340018287438)) z69))) z23)) (z1 (z3 (z0 (z8 z39 (z10 z113 z118)) (z10 z113 z338)) (z0 (z11
  z66 z109) z23)) z35)))) (z7 (z6 z63 (z4 (z1 (z5 z36 (z2 z46 z55)) (z3 (z0 (z8 z39 (z10 z45 z118)) (z11 z90 z296)) (z0 (z8 z39 z536) z23))) (z1 (z5 z36 (z2
  z46 z55)) z35))) z79)) (z9 z208 (z7 (z6 z63 (z4 (z1 (z5 (z2 z46 (z3 (z0 (z10 z45 (z11 z90 z135)) (z8 (z31 z141 (z53 z314 z220)) z255)) (z0 (z10 z45 z298)
  z23))) (z2 z46 z55)) (z5 (z2 z208 (z3 (z0 (z10 z45 (z11 z90 z135)) (z8 (z10 z208 (.H 204881180154)) z255)) (z8 z208 z316))) (z3 (z0 (z10 z45 (z11 z90
  z455)) (z11 z90 z296)) (z0 (z10 z45 z298) z23)))) (z1 (z5 z208 (z2 z46 z55)) z35))) z79)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case185 : Valid 0x20008004801000c20c0c901c4052086 0x7801e01700b006c0325e33329e28fa8378 := ⟨t185, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t186 : Tree 13 :=
  (z38 (.P 0xcba6598742301 0xcba7659842301) (z17 z64 (z15 z51 (z22 z251 (z12 z14 (z29 z668 (z21 z85 (z20 z65 (z32 z215 (z43 z595 (z71 z151 (z62 z144 (z72
  z380 (z108 z596 (z28 z48 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35)) (z7 (z4 (z3 z114 (z0 (z10 z45 z298) z23)) (z1 (z2 z46 (.G 5 0x98540))
  z35)) z79)) (z18 (z9 (z7 (z6 z63 (z4 (z3 z99 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z6 z63 (z4 (z1 (z5 z36 (z2 z61 z55)) (z2
  z61 z300)) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z597) z23))) z35)))) (z7 (z6 z63 (z1 (z5 z36 (z2 z46 z55)) (z3 (z0 z14 z254) (z0 (z8 z39 z536) z23)))) z79))
  (z9 z208 (z7 (z6 z63 (z4 (z1 (z2 z46 (z3 (z0 (z10 z45 (.H 3131965497712)) (z11 z90 z327)) (z0 (z10 z45 z298) z23))) (z5 (z2 z208 (.H 204881179830)) z210))
  (z5 z208 z514))) z79)))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case186 : Valid 0x8004801000c00c0c901c4052086 0x3c01700b006c0323e31328e287a8178 := ⟨t186, by decide +kernel⟩

def t187 : Tree 13 :=
  z669
theorem case187 : Valid 0x11004801000c10c04901c4052186 0xe00b006c0320e30b286283a8078 := ⟨t187, by decide +kernel⟩

def t188 : Tree 13 :=
  z89
theorem case188 : Valid 0x8010004801000c10c04909c4052086 0xf00b006c0320e30b286283a8178 := ⟨t188, by decide +kernel⟩

def t189 : Tree 13 :=
  z40
theorem case189 : Valid 0x4010004801000c10c04901c4452086 0x800f00b006c0320e30b28e283a8178 := ⟨t189, by decide +kernel⟩

def t190 : Tree 13 :=
  z13
theorem case190 : Valid 0x10010004801000c10c14901c4052086 0xc00f00b006c0320e30b28e287a8178 := ⟨t190, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t191 : Tree 13 :=
  (z38 z594 (z17 z64 (z15 z51 (z22 z37 (z12 z421 (z29 (z21 z85 (z20 z65 (z32 (.P 0xc9865ab742301 0xc67ba59842301) (z16 z352 (z43 z319 (z28 z48 (z26 (z18 (z9
  (z6 z94 (z4 z83 (z1 (z5 z36 (z2 z60 z55)) z35))) (z4 z13 (z2 z60 z91))) (z9 (z7 (z6 z94 (z0 (z8 z230 (z10 z45 z118)) (z8 z230 z255))) (z4 z83 (z2 z60
  z195))) (z4 z13 (z2 z60 z91)))) (z18 (z9 (z7 (z6 z80 (z4 (z3 z99 (z8 z230 (z31 z166 (z27 (z53 z115 (.H 3341310739672)) z69)))) (z1 (z5 z36 (z2 z60 z55))
  z35))) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z4 z13 (z2 z60 z91))) (z9 (z7 (z6 (z4 (z5 (z31 z166 (z53 (.S 7 5 0xb9830) z220)) (z2 z60 (z0 (z8 z230
  (z10 z45 (.H 625001651612))) (z8 z230 z255)))) (z1 (z2 z60 (z0 (z10 z45 (z11 z66 z135)) (z8 z230 z255))) z35)) (z0 (z8 z230 (z10 z45 z118)) (z8 z230
  z255))) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z4 z13 (z2 z60 z91))))))))))) (z28 z48 (z9 (z7 (z4 (z2 z60 (z3 z99 (z0 (z10 z45 z340) z23))) (z2 z60
  (z3 (z10 z113 z340) (z0 (z10 z45 (.H 205018919648)) z23)))) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z4 z13 (z2 z60 z91))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case191 : Valid 0x20010004801000c30c04901c4052086 0x1c00f00b006c0320e31b28e287a8178 := ⟨t191, by decide +kernel⟩

def t192 : Tree 13 :=
  z64
theorem case192 : Valid 0x10002010004801000c10c04911c4052286 0x3c00f00b006c0322e31b28e287a8178 := ⟨t192, by decide +kernel⟩

def t193 : Tree 13 :=
  z51
theorem case193 : Valid 0x8002010004801000c10c04901c4852286 0x1003c00f00b006c0322e31b29e287a8178 := ⟨t193, by decide +kernel⟩

def t194 : Tree 13 :=
  (.P 0xcb8659a742301 0xcb67a59842301)
theorem case194 : Valid 0x20002010004801000c10c24901c4052286 0x1803c00f00b006c0322e31b29e28fa8178 := ⟨t194, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t195 : Tree 13 :=
  (z12 z14 (z29 z263 (z21 z85 (z20 z65 (z32 (.P 0xca8659b742301 0xc6b7a59842301) (z16 z78 (z43 z409 (z28 z48 (z26 (z18 (z9 (z6 z94 (z5 z112 (z2 (z3 z86 (z0
  (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z55))) (z7 (z6 z80 (z1 (z5 z112 (z2 z46 z55)) (z5 z112 (z3 (z0 (z8 z111 (z10 z45 z118)) (z8 z111 (.H
  624969924952))) (z0 (z10 z45 z176) z23))))) z93)) (z9 (z1 (z5 z112 (z3 z86 (z0 (z8 (z31 z138 (z27 (z53 (.S 7 5 0xba530) (z97 z177 z453)) z69)) (z11 z66
  z159)) z23))) (z5 z112 z210)) (z7 (z1 (z5 z112 (z2 z46 (z3 (z0 (z8 z111 (z10 z45 z463)) (z8 z111 z255)) (z0 (z10 z45 z176) z23)))) (z5 z112 z210)) z93)))
  (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 (z31 z166 (z27 (z53 z115 (.H 3340018287438)) z69))) z23)) (z5 z112 (z3 (z31 z191 (z27 (z53 z115 (.H 3330290779096)) z69))
  (z0 (z8 z39 z598) z23)))) (z7 (z6 z80 (z1 (z5 z112 (z2 z46 z55)) (z5 z112 (z2 (z0 (z8 z39 (z10 z45 z118)) (z10 (z11 z158 z139) (.H 204880981832))) z55))))
  z93)) (z9 (z7 (z6 (z1 (z2 z46 (z3 (z0 (z10 z113 (z11 z66 z135)) (z8 (z31 z191 (z53 (.S 7 5 0xba830) z220)) z255)) (z0 (z10 z45 (z11 z66 z135)) z23))) (z5
  z112 z210)) (z1 (z5 z112 (z2 z46 z55)) (z5 z112 z210))) (z6 (z1 (z5 z112 (z3 (z0 (z8 (z31 z191 (z53 (.S 7 5 0xba830) z220)) (z11 z66 z159)) (z10 z113
  z512)) (z8 (z10 z102 z511) z316))) (z5 z112 z210)) (z4 (z5 z112 (z2 z61 z55)) (z1 (z5 z112 (z3 (z0 (z10 z113 (z11 z66 (.H 624965750468))) (z10 z113 z512))
  (z0 (z11 z66 z459) z23))) (z5 z112 z210))))) (z7 (z6 (z1 (z2 z46 (z0 (z10 z45 (z11 z66 z135)) (z8 (z10 z102 (.H 204880981832)) z255))) (z5 z112 z210)) (z1
  (z5 z112 (z2 z46 z55)) (z5 z112 z210))) z93))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case195 : Valid 0x2010004801000c10c04901c4052286 0x3803c00f00b006c0322e33b29e28fa8178 := ⟨t195, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t196 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z37 (z12 z14 (z29 z14 (z28 z48 (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z340) z23))) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z359) z23)))
  z35)) (z4 (z1 (z2 z61 (z3 z99 (z0 (z11 z66 z513) z23))) (z2 z61 z247)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35))) (z7 (z4 (z1 (z2 z46 (z3 (z0 (z10 z45
  z340) (z11 z90 z327)) (z0 (z10 z45 z176) z23))) (z3 (z0 z14 z254) (z0 (z10 z45 z176) z23))) (z1 (z2 z46 z91) z35)) z93))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case196 : Valid 0x10004801000c10c04901c4052086 0x3e00f00b006c0322e31b28e287a8378 := ⟨t196, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t197 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 (.P 0xcba6589742301 0xcba6759842301) (z19 z13 (z38 z171 (z17 z64 (z15 z51 (z22 (.P 0xcb9658a742301 0xcb6a759842301) (z12 z37 (z29
  z260 (z28 z48 (z26 (z18 (z7 (z6 z126 (z4 (z3 z114 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z6 z126 (z4 (z1 (z5 z70 (z3 z114 (z0
  (z8 z39 (z11 z66 z159)) z23))) (z5 z70 (.H 624934023160))) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35)))) (z7 (z6 z126 (z4 (z1 (z5 z70 (z2 z46 z55)) (z5 z70
  z210)) (z1 (z5 (z3 z14 (z0 (z8 (.S 7 5 0xa9530) (z10 z45 z118)) z23)) (z2 z46 z55)) z35))) (z6 z126 z283))) (z18 (z9 (z7 (z6 z126 (z4 (z3 z99 (z0 (z8 z39
  (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z6 z126 (z4 (z1 (z5 z36 (z2 z61 z55)) (z2 z61 z146)) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z597) z23)))
  z35)))) (z6 z126 (z4 (z1 (z5 z36 (z3 (z0 (z8 z39 (z11 z90 z159)) (z11 z90 z327)) (z0 (z8 z39 z536) z23))) (z3 (z0 z14 z254) (z0 (z8 z39 z536) z23))) (z1
  (z5 z36 (.H 2922552237784)) z35)))) (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z127) z23))) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z127) z23))) z35)) (z6 z126
  z283)) (z7 (z6 z126 (z4 (z1 (z2 z46 (z3 (z0 (z10 z45 z127) (z11 z90 z327)) (z0 (z10 z45 (.H 3109925579800)) z23))) (z3 (z0 z14 z254) (z0 (z10 z45 (.H
  3109925579800)) z23))) (z1 (z2 z46 (.H 2911566289432)) z35))) (z6 z126 z283))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case197 : Valid 0x1004801000c00c04901c4052186 0x1e00b006c0321e30b286283a8078 := ⟨t197, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t198 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z13 (z19 z13 (z38 z13 (z17 z64 (z15 z51 (z22 z37 (z12 z37 (z29 z37 (z28 z48 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23))
  z35)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93)) (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 (z2 z61 z55)) (z2 z61 z392)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z4 (z1
  z13 z360) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z597) z23))) z35))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 (.H 2921259785550)) z35))) z93)) (z9 (z7 (z6 (z4 (z2 z61 (z3
  z99 (z0 (z10 z45 z253) z23))) (z5 (z3 z14 (z8 (.S 7 5 0xa9830) z316)) z514)) (z4 (z1 (z5 z13 (z2 z61 z55)) (z2 z61 (.H 624928355428))) (z1 (z2 z46 (z3 z14
  (z0 (z10 z45 z359) z23))) z35))) (z6 (z4 (z1 z13 z360) (z5 (z2 z120 z195) z514)) z283)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case198 : Valid 0x4801000c00c04901c4052086 0x1f00b006c0321e30b286283a8178 := ⟨t198, by decide +kernel⟩

def t199 : Tree 13 :=
  z157
theorem case199 : Valid 0x4004001000c00c04905c4052006 0xb806c0320e303282281a80f8 := ⟨t199, by decide +kernel⟩

def t200 : Tree 13 :=
  z30
theorem case200 : Valid 0x2004001000c00c04901c4252006 0x400b806c0320e303286281a80f8 := ⟨t200, by decide +kernel⟩

def t201 : Tree 13 :=
  z214
theorem case201 : Valid 0x18004001000c10c0c901c4052006 0x600b806c0320e303286283a80f8 := ⟨t201, by decide +kernel⟩

def t202 : Tree 13 :=
  z30
theorem case202 : Valid 0x9004001000c00c0c901c4052106 0x1600b806c0321e303286283a80f8 := ⟨t202, by decide +kernel⟩

def t203 : Tree 13 :=
  z89
theorem case203 : Valid 0x8008004001000c00c0c909c4052006 0x1700b806c0321e303286283a81f8 := ⟨t203, by decide +kernel⟩

def t204 : Tree 13 :=
  z40
theorem case204 : Valid 0x4008004001000c00c0c901c4452006 0x801700b806c0321e30328e283a81f8 := ⟨t204, by decide +kernel⟩

def t205 : Tree 13 :=
  z448
theorem case205 : Valid 0x10008004001000c00c1c901c4052006 0xc01700b806c0321e30328e287a81f8 := ⟨t205, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t206 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z251 (z12 z663 (z29 (z21 z85 (z20 z65 (z32 z215 (z16 (.P 0xc8765ab931402 0xc675ba9824031) (z43 z142 (z28 z48 (z26 (z18 (z9 (z6 z63
  (z31 z138 (z27 (z53 z115 z461) z69))) (z6 z63 (z31 (z53 z339 z461) (z27 (z53 z115 (.H 205051240302)) z69)))) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221)))
  (z9 z30 (z6 z63 z198))))))))) (z28 z48 (z26 (z18 (z9 (z6 z63 (z3 z86 (z0 (z8 z39 z413) z23))) (z6 z63 (z3 (z8 z111 z413) (z0 (z8 z39 (.H 205017228078))
  z23)))) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30 (z6 z63 z198)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case206 : Valid 0x22008004001000c20c0c901c4052206 0x1c01700b806c0321e31328e287a81f8 := ⟨t206, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t207 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z251 (z12 (z29 (.P 0xcb87659a31402 0xcb56a98724031) (z28 z48 (z26 (z18 (z9 (z4 z83 (z3 z86 (z11 z110 z109))) (z7 (z6 z63 (z4 (z3
  z114 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30 (z6 z63 z198))))) (z29
  (z21 z85 (z20 z65 (z32 z215 (z16 z76 (z43 (z28 z48 (z26 (z18 (z9 (z7 (z6 z63 (z4 z83 (z1 (z5 z36 (z2 z46 z55)) z35))) (z6 z63 (z4 z83 (z1 (z5 z36 (z2 (z3
  z86 (z0 (z8 z39 (z11 z66 z159)) (z10 (z11 z158 (z31 z138 (z27 z76 (z87 (z97 z317 z570) z468)))) z180))) z55)) z35)))) (z7 (z6 z63 (z4 (z3 z114 (z0 (z8 z39
  (z10 z45 z118)) (z27 z76 (z137 z231 z282)))) (z1 (z5 z36 (z2 z46 z55)) z35))) z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30 (z6 z63 z198))))
  (z28 z48 (z26 (z18 (z9 (z6 z63 (z31 z138 (z27 (z53 z115 z461) z69))) (z7 (z6 z63 (z4 (z31 z207 (z27 (z53 z115 (.H 205051240302)) z69)) (z1 (z5 z36 (z2 z46
  z55)) z35))) z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30 (z6 z63 z198))))))))) (z28 z48 (z26 (z18 (z9 (z6 z63 (z3 z86 (z0 (z8 z39 z413)
  z23))) (z7 (z6 z63 (z4 (z3 z114 (z0 (z8 z39 (.H 205017228078)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9
  z30 (z6 z63 z198)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case207 : Valid 0x20008004001000c20c0c901c4052006 0x1e01700b806c0321e31328e287a83f8 := ⟨t207, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t208 : Tree 13 :=
  (z38 (z17 z64 (z15 z51 (z22 z251 (z12 z14 (z29 (z21 z85 (z20 z65 (z32 z215 (z16 z78 (z43 z142 (z28 z48 (z26 (z18 (z9 (z6 z63 (z31 z138 (z27 (z53 z115
  z461) z69))) (z7 (z6 z63 (z4 (z1 (z5 z70 (z2 z46 z55)) (z0 (z8 z39 (z10 z45 z118)) (z11 z95 z139))) (z1 (z5 z36 (z2 z46 z55)) (z0 z14 (z11 z95 z139)))))
  z79)) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30 (z6 z63 z198))))))))) (z28 z48 (z26 (z18 (z9 (z6 z63 (z3 z86 (z0 (z8 z39 z413) z23))) (z6 z63 (z3
  (z8 z111 z413) (z0 (z8 z39 (.H 205017228078)) z23)))) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30 (z6 z63 z198))))))))) (z28 z48 (z26 (z18 (z9 (z6
  z63 (z4 z83 (z1 (z5 z36 z382) z35))) (z6 z63 (z4 (z5 z70 z382) (z1 (z5 z36 (.H 204983215854)) z35)))) (z9 (z7 z30 (z6 z63 z178)) (z6 z63 z221))) (z9 z30
  (z6 z63 z198)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case208 : Valid 0x8004001000c00c0c901c4052006 0x3c01700b806c0323e31328e287a81f8 := ⟨t208, by decide +kernel⟩

def t209 : Tree 13 :=
  z89
theorem case209 : Valid 0x8011004001000c10c04909c4052106 0xe00b806c0320e30b286283a80f8 := ⟨t209, by decide +kernel⟩

def t210 : Tree 13 :=
  z40
theorem case210 : Valid 0x4011004001000c10c04901c4452106 0x800e00b806c0320e30b28e283a80f8 := ⟨t210, by decide +kernel⟩

def t211 : Tree 13 :=
  z13
theorem case211 : Valid 0x10011004001000c10c14901c4052106 0xc00e00b806c0320e30b28e287a80f8 := ⟨t211, by decide +kernel⟩

def t212 : Tree 13 :=
  z586
theorem case212 : Valid 0x20011004001000c30c04901c4052106 0x1c00e00b806c0320e31b28e287a80f8 := ⟨t212, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t213 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 (.P 0xcb65a79813042 0xcb8657a913042) (z12 (.P 0xcb7659a831402 0xcb675a9824031) (z29 z160 (z21 z85 (z20 z65 (z32 (.P 0xca65b79813042
  0xc8b657a913042) (z16 (.P 0xca7659b831402 0xc6b75a9824031) (z43 z320 (z71 z151 (z62 z144 (z58 (.P 0xba7659c831402 0x6cb75a9824031) (z108 (.S 0 5 0xc9821)
  (z28 z48 (z26 (z18 (z3 (z8 z111 (z31 z264 (z27 (z53 z115 z464) z69))) (z0 (z8 z39 (z31 z76 (z27 (z53 z115 (.H 205022896782)) z69))) z23)) (z9 (z4 z83 (z1
  (z2 z75 (z3 z86 (z0 (z10 (z31 z138 (z27 (z87 (.S 8 5 0xba540) (z97 z177 z508)) z69)) (z11 z66 z135)) z23))) (z5 (z3 z86 (z8 (z11 z155 z337) z383)) z210)))
  (z7 (z6 (z4 (z1 (z2 z75 (z3 z114 (z0 (z10 z45 (z11 z66 z135)) z23))) (z5 z70 z210)) (z5 z473 (z2 z75 (z3 (z0 (z8 z111 (z10 z45 z463)) (z8 z111 z344)) (z0
  (z10 z45 z343) z23))))) (z4 (z5 z70 (z2 z75 z55)) (z2 z75 (z3 (z0 (z8 z111 (z10 z45 z118)) (z8 z111 z344)) (z0 (z10 z45 z343) z23))))) (z6 (z1 (z5 z473
  (z3 (z0 (z8 z111 (z11 z66 z159)) (z8 z111 z344)) (z8 (z10 z102 z460) z383))) (z5 z473 z210)) (z4 (z5 z70 (z2 z75 z55)) (z1 (z2 z75 (z3 (z0 (z8 z111 (z11
  z66 z510)) (z8 z111 z344)) (z0 (z11 z66 z471) z23))) (z5 (z3 (z31 z264 (z53 (z97 z252 z457) (.H 204886847886))) (z8 (z11 z155 z337) z383)) z210)))))))
  (z18 (z6 z473 (z1 (z5 z36 (z2 z75 z55)) (z5 (z0 (z8 z39 (z27 (z53 z115 z464) (z53 (z97 z252 (.G 5 0xb9641)) (.H 204879290910)))) (z8 (z11 z155 z139) (.H
  204879290586))) (z2 z75 z55)))) z106)))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case213 : Valid 0x2011004001000c10c04901c4052306 0x3c00e00b806c0322e31b28e287a80f8 := ⟨t213, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t214 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z37 (z12 z599 (z29 z14 (z28 z48 (z26 (z18 (z4 (z5 z70 (z3 z114 (z0 (z8 z39 z345) z23))) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 (.H
  204986994990)) z23))) z35)) (z4 (z1 (z5 z70 (z3 z114 (z0 (z11 z66 (.H 3109959588784)) z23))) (z5 z70 z384)) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35)))
  (z18 (z4 (z1 (z5 z36 (z3 (z0 (z8 z39 z345) (z11 z90 z327)) (z0 (z8 z39 z199) z23))) (z3 (z0 z14 z254) (z0 (z8 z39 z199) z23))) (z1 (z5 z36 z193) z35))
  z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case214 : Valid 0x11004001000c10c04901c4052106 0x3e00e00b806c0322e31b28e287a82f8 := ⟨t214, by decide +kernel⟩

def t215 : Tree 13 :=
  z89
theorem case215 : Valid 0x8010004001000c10c04909c4052006 0xf00b806c0320e30b286283a81f8 := ⟨t215, by decide +kernel⟩

def t216 : Tree 13 :=
  z40
theorem case216 : Valid 0x4010004001000c10c04901c4452006 0x800f00b806c0320e30b28e283a81f8 := ⟨t216, by decide +kernel⟩

def t217 : Tree 13 :=
  z13
theorem case217 : Valid 0x10010004001000c10c14901c4052006 0xc00f00b806c0320e30b28e287a81f8 := ⟨t217, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t218 : Tree 13 :=
  (z38 z670 (z17 z64 (z15 z51 (z22 z37 (z12 z421 (z29 (z21 z85 (z20 z65 (z32 z56 (z16 z352 (z43 (z28 z48 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 (z2 z60
  z55)) z35))) (z4 z13 (z2 z60 z91))) (z9 (z7 (z6 z94 (z4 z83 (z1 (z5 (z2 z60 (z3 z86 (z0 (z10 z45 (z11 z66 z135)) (z8 (z11 z155 (z31 z138 (z27 z76 (z53
  (z97 z252 z570) (.G 5 0xb7641))))) z255)))) (z2 z60 z55)) z35))) (z4 z83 (z2 z60 z195))) (z4 z13 (z2 z60 z91)))) (z18 (z9 (z7 (z6 z80 (z4 (z3 z99 (z0 (z8
  z39 (z10 z45 z118)) (z27 z76 (z137 z231 z282)))) (z1 (z5 z36 (z2 z60 z55)) z35))) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z4 z13 (z2 z60 z91)))
  z106))) (z28 z48 (z26 (z9 (z7 (z4 z83 (z2 z60 (z31 z138 (z27 (z87 z194 (.H 205052931872)) z69)))) (z4 z83 (z2 z60 z195))) (z4 z13 (z2 z60 z91))) (z18 (z9
  (z7 (z6 z80 (z4 (z31 z166 (z27 (z53 z115 z537) z69)) (z1 (z5 z36 (z2 z60 z55)) z35))) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z4 z13 (z2 z60 z91)))
  z106)))))))) (z28 z48 (z26 (z9 (z7 (z4 z83 (z2 z60 (z3 z86 (z0 (z10 z45 (.H 205018919648)) z23)))) (z4 z83 (z2 z60 z195))) (z4 z13 (z2 z60 z91))) (z18 (z9
  (z7 (z6 z80 (z4 (z3 z99 (z0 (z8 z39 z199) z23)) (z1 (z5 z36 (z2 z60 z55)) z35))) (z4 (z1 z13 (z2 z60 z247)) (z2 z60 z195))) (z4 z13 (z2 z60 z91)))
  z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case218 : Valid 0x20010004001000c30c04901c4052006 0x1c00f00b806c0320e31b28e287a81f8 := ⟨t218, by decide +kernel⟩

def t219 : Tree 13 :=
  z64
theorem case219 : Valid 0x10002010004001000c10c04911c4052206 0x3c00f00b806c0322e31b28e287a81f8 := ⟨t219, by decide +kernel⟩

def t220 : Tree 13 :=
  z51
theorem case220 : Valid 0x8002010004001000c10c04901c4852206 0x1003c00f00b806c0322e31b29e287a81f8 := ⟨t220, by decide +kernel⟩

def t221 : Tree 13 :=
  z37
theorem case221 : Valid 0x20002010004001000c10c24901c4052206 0x1803c00f00b806c0322e31b29e28fa81f8 := ⟨t221, by decide +kernel⟩

def t222 : Tree 13 :=
  z14
theorem case222 : Valid 0x40002010004001000c50c04901c4052206 0x3803c00f00b806c0322e33b29e28fa81f8 := ⟨t222, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t223 : Tree 13 :=
  (z21 z85 (z20 z65 (z32 z56 (z16 z78 (z43 z142 (z28 z48 (z26 (z18 (z9 (z4 z83 (z1 (z5 z36 (z31 z138 (z27 (z53 z115 (z97 z177 z453)) z69))) (z0 z14 (z11 z95
  z139)))) (z7 (z6 z80 (z4 (z1 (z5 z70 (z2 z46 z55)) (z0 (z8 z39 (z10 z45 z118)) (z11 z95 z139))) (z1 (z5 z36 (z2 z46 z55)) (z0 z14 (z11 z95 z139))))) z93))
  (z9 (z4 z83 (z1 (z11 z95 (z31 z138 (z27 (z97 z177 z462) z69))) (z0 z14 (z11 z95 z139)))) (z7 (z6 (z4 (z1 (z2 z46 (z0 (z10 z45 (z11 z95 z135)) (z8 (z10
  z102 (z11 z95 z135)) z255))) (z5 z70 z210)) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z343) (z8 (z10 z102 z343) z255)))) (z5 (z2 z120 (z3 z14 (z0 z14 (z8 (z10 z102
  z343) z255)))) z210))) (z4 (z1 (z5 z70 (z2 z46 z55)) (z5 z70 z210)) (z1 (z2 z46 (z3 z14 (z11 z95 z471))) (z0 z14 (z11 z95 z139))))) z93))) (z18 (z9 (z4
  (z31 z166 (z27 (z53 z115 z537) z69)) (z1 (z5 z36 (z3 z14 (z11 z95 z459))) (z0 z14 (z11 z95 z139)))) (z7 (z6 z80 (z1 (z5 z36 (z2 z46 z55)) (z0 (z8 z39 (z10
  z45 z118)) (z11 z95 z139)))) z93)) z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case223 : Valid 0x4002010004001000c10c04901c4052606 0x7803c00f00b806c0326e33b29e28fa81f8 := ⟨t223, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t224 : Tree 13 :=
  (z21 z85 (z20 z65 (z32 z56 (z16 z78 (z43 z76 (z28 z48 (z26 (z18 (z9 (z3 z86 (z0 (z8 z39 (z31 z138 (z27 (z53 z115 (.H 205022896782)) z69))) z23)) (z7 (z3
  (z8 z111 (z31 z264 (z27 (z53 z115 z464) z69))) (z0 (z10 z45 z176) z23)) z93)) (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 (z31 z138 (z27 (z97 z177 z522) z69)))
  z23)) (z5 (z3 z86 (z8 (z11 z155 z337) z383)) z210))) (z7 (z3 (z31 z264 (z27 (z87 z194 z474) z69)) (z0 (z10 z45 z176) z23)) z93))) (z18 (z9 (z3 (z31 z191
  (z27 (z53 z115 z537) z69)) (z0 (z8 z39 z199) z23)) (z7 (z6 z80 (z1 (z5 z36 (z2 z46 z55)) (z5 (z0 (z8 z39 (z10 z45 z118)) (z8 (z11 z155 z139) (.H
  204879290586))) (z2 (z0 (z8 z39 (z10 z45 z118)) (z10 (z11 z158 z139) (.H 204880981832))) z55)))) z93)) z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case224 : Valid 0x2010004001000c10c04901c4052206 0x7c03c00f00b806c0326e33b29e28fa85f8 := ⟨t224, by decide +kernel⟩

def t225 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z37 (z12 z14 (z29 z14 (z28 z48 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35)) (z7 (z4 (z3 z114 (z0 (z10 z45 z176)
  z23)) (z1 (z2 z46 z91) z35)) z93)) (z18 (z9 (z4 (z3 z99 (z0 (z8 z39 z199) z23)) (z1 (z5 z36 z193) z35)) (z7 (z6 z80 (z1 (z5 z36 (z2 z46 z55)) (z3 (z0 z14
  z254) (z0 (z8 z39 z199) z23)))) z93)) z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case225 : Valid 0x10004001000c10c04901c4052006 0x3e00f00b806c0322e31b28e287a83f8 := ⟨t225, by decide +kernel⟩

def t226 : Tree 13 :=
  z89
theorem case226 : Valid 0x8001004001000c00c04909c4052106 0x1e00b806c0321e30b286283a80f8 := ⟨t226, by decide +kernel⟩

def t227 : Tree 13 :=
  z40
theorem case227 : Valid 0x4001004001000c00c04901c4452106 0x801e00b806c0321e30b28e283a80f8 := ⟨t227, by decide +kernel⟩

def t228 : Tree 13 :=
  z13
theorem case228 : Valid 0x10001004001000c00c14901c4052106 0xc01e00b806c0321e30b28e287a80f8 := ⟨t228, by decide +kernel⟩

def t229 : Tree 13 :=
  z13
theorem case229 : Valid 0x20001004001000c20c04901c4052106 0x1c01e00b806c0321e31b28e287a80f8 := ⟨t229, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t230 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z37 (z12 z37 (z29 z160 (z21 z85 (z20 z65 (z32 z56 (z16 z56 (z43 z320 (z28 z48 (z26 (z18 (z9 (z7 (z6 z94 (z3 z86 (z0 (z8 z39 (z10
  z45 z118)) z23))) (z6 z94 (z1 (z5 z36 (z2 z75 z55)) (z2 z75 z146)))) (z7 (z6 z80 (z3 (z8 z111 (z31 z264 (z27 (z53 z115 z464) z69))) (z0 (z8 z39 (z10 z45
  z118)) z23))) (z1 z13 (z2 z75 z146)))) (z9 (z7 (z2 z75 (z3 z86 (z0 (z10 z45 z127) z23))) (z6 z94 z283)) (z7 (z2 z75 (z3 (z0 (z10 z45 z127) (z8 z111 z344))
  (z0 (z10 z45 z127) z23))) (z1 z13 (z2 z75 z146))))) (z18 (z9 (z7 (z6 z80 (z1 (z5 z36 (z2 z75 z55)) (z2 z75 (z3 (z0 (z8 z39 (z10 z113 z118)) (z10 z113
  z526)) (z0 (z8 z39 z199) z23))))) (z1 (z5 z36 (z2 z75 (z3 (z0 (z8 z39 (z10 z113 z463)) (z10 z113 z180)) (z0 (z8 z39 z199) z23)))) (z2 z75 z146))) (z7 (z6
  z80 (z4 z13 (z2 z75 (.H 2911566289432)))) (z1 z13 (z2 z75 z146)))) z106)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case230 : Valid 0x2001004001000c00c04901c4052306 0x3c01e00b806c0323e31b28e287a80f8 := ⟨t230, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t231 : Tree 13 :=
  (z17 z64 (z15 z51 (z22 z37 (z12 z37 (z29 z14 (z28 z48 (z26 (z18 (z4 (z5 z70 (z3 z114 (z0 (z8 z39 z345) z23))) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 (.H
  204986994990)) z23))) z35)) (z9 (z7 (z4 z83 (z1 (z2 z46 (z3 z86 (z0 (z10 z45 z127) z23))) z35)) (z6 z94 z283)) (z7 (z4 (z1 (z2 z46 (z3 z114 (z0 (z10 z45
  z127) z23))) (z5 z70 z384)) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z328) z23))) z35)) (z6 (z4 (z3 z114 (z8 (z10 z102 z460) z383)) (z5 (z2 z120 (.H
  2899215887300)) (.H 204883068750))) z283)))) (z18 (z4 (z1 (z5 z36 (z3 (z0 (z8 z39 z345) (z11 z90 z327)) (z0 (z8 z39 z199) z23))) (z3 (z0 z14 z254) (z0 (z8
  z39 z199) z23))) (z1 (z5 z36 z193) z35)) z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case231 : Valid 0x1004001000c00c04901c4052106 0x3e01e00b806c0323e31b28e287a82f8 := ⟨t231, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t232 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z13 (z19 z13 (z38 z13 (z28 z48 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z382) z35))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 (.H
  204951093198)) z35))) z93)) (z9 (z7 (z6 z94 (z4 z83 (z1 (z2 z46 (.H 2911566286192)) z35))) (z6 z94 z178)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93))) (z18
  (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 z382) (z2 z61 z392)) (z1 (z5 z36 z193) z35))) (z4 (z1 z13 z360) (z1 (z5 z36 z193) z35))) (z7 (z6 z80 z198) z93))
  z106))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case232 : Valid 0x4001000c00c04901c4052006 0x1f00b806c0321e30b286283a81f8 := ⟨t232, by decide +kernel⟩

def t233 : Tree 13 :=
  z157
theorem case233 : Valid 0x4008801000c08c00905c4052086 0x7006c03206307282281a8078 := ⟨t233, by decide +kernel⟩

def t234 : Tree 13 :=
  z30
theorem case234 : Valid 0x2008801000c08c00901c4252086 0x4007006c03206307286281a8078 := ⟨t234, by decide +kernel⟩

def t235 : Tree 13 :=
  z30
theorem case235 : Valid 0x8008801000c08c08901c4052086 0x6007006c03206307286283a8078 := ⟨t235, by decide +kernel⟩

def t236 : Tree 13 :=
  z664
theorem case236 : Valid 0x10008801000c18c00901c4052086 0xe007006c0320630f286283a8078 := ⟨t236, by decide +kernel⟩

def t237 : Tree 13 :=
  z89
theorem case237 : Valid 0x8001008801000c08c00909c4052186 0x1e007006c0321630f286283a8078 := ⟨t237, by decide +kernel⟩

def t238 : Tree 13 :=
  z40
theorem case238 : Valid 0x4001008801000c08c00901c4452186 0x801e007006c0321630f28e283a8078 := ⟨t238, by decide +kernel⟩

def t239 : Tree 13 :=
  (.P 0xcba6598713042 0xcba7659813042)
theorem case239 : Valid 0x10001008801000c08c10901c4052186 0xc01e007006c0321630f28e287a8078 := ⟨t239, by decide +kernel⟩

def t240 : Tree 13 :=
  z671
theorem case240 : Valid 0x20001008801000c28c00901c4052186 0x1c01e007006c0321631f28e287a8078 := ⟨t240, by decide +kernel⟩

def t241 : Tree 13 :=
  z171
theorem case241 : Valid 0x2001008801000c08c00901c4052386 0x3c01e007006c0323631f28e287a8078 := ⟨t241, by decide +kernel⟩

def t242 : Tree 13 :=
  z64
theorem case242 : Valid 0x10000001008801000c08c00911c4052186 0x3e01e007006c0323631f28e287a8278 := ⟨t242, by decide +kernel⟩

def t243 : Tree 13 :=
  z51
theorem case243 : Valid 0x8000001008801000c08c00901c4852186 0x1003e01e007006c0323631f29e287a8278 := ⟨t243, by decide +kernel⟩

def t244 : Tree 13 :=
  (.P 0xcb965a8713042 0xcb7a659813042)
theorem case244 : Valid 0x20000001008801000c08c20901c4052186 0x1803e01e007006c0323631f29e28fa8278 := ⟨t244, by decide +kernel⟩

def t245 : Tree 13 :=
  z672
theorem case245 : Valid 0x40000001008801000c48c00901c4052186 0x3803e01e007006c0323633f29e28fa8278 := ⟨t245, by decide +kernel⟩

def t246 : Tree 13 :=
  z260
theorem case246 : Valid 0x4000001008801000c08c00901c4052586 0x7803e01e007006c0327633f29e28fa8278 := ⟨t246, by decide +kernel⟩

def t247 : Tree 13 :=
  z85
theorem case247 : Valid 0x20000000001008801000c08c00921c4052186 0x7c03e01e007006c0327633f29e28fa8678 := ⟨t247, by decide +kernel⟩

def t248 : Tree 13 :=
  z65
theorem case248 : Valid 0x10000000001008801000c08c00901c5052186 0x2007c03e01e007006c0327633f2be28fa8678 := ⟨t248, by decide +kernel⟩

def t249 : Tree 13 :=
  (.P 0xca965b8713042 0xc7ba659813042)
theorem case249 : Valid 0x40000000001008801000c08c40901c4052186 0x3007c03e01e007006c0327633f2be29fa8678 := ⟨t249, by decide +kernel⟩

def t250 : Tree 13 :=
  (.P 0xca9658b731402 0xc6ba759824031)
theorem case250 : Valid 0x80000000001008801000c88c00901c4052186 0x7007c03e01e007006c0327637f2be29fa8678 := ⟨t250, by decide +kernel⟩

def t251 : Tree 13 :=
  z313
theorem case251 : Valid 0x8000000001008801000c08c00901c4052986 0xf007c03e01e007006c032f637f2be29fa8678 := ⟨t251, by decide +kernel⟩

def t252 : Tree 13 :=
  z151
theorem case252 : Valid 0x40000000000001008801000c08c00941c4052186 0xf807c03e01e007006c032f637f2be29fa8e78 := ⟨t252, by decide +kernel⟩

def t253 : Tree 13 :=
  z144
theorem case253 : Valid 0x20000000000001008801000c08c00901c6052186 0x400f807c03e01e007006c032f637f2fe29fa8e78 := ⟨t253, by decide +kernel⟩

def t254 : Tree 13 :=
  (.P 0xba9658c731402 0x6cba759824031)
theorem case254 : Valid 0x100000000000001008801000d08c00901c4052186 0x600f807c03e01e007006c032f637f2fe2bfa8e78 := ⟨t254, by decide +kernel⟩

def t255 : Tree 13 :=
  z449
theorem case255 : Valid 0x10000000000001008801000c08c00901c4053186 0x1600f807c03e01e007006c033f637f2fe2bfa8e78 := ⟨t255, by decide +kernel⟩

def t256 : Tree 13 :=
  z48
theorem case256 : Valid 0x1008809008c08c00901c4052186 0x1700f807c03e01e007006c033f637f2fe2bfa9e78 := ⟨t256, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t257 : Tree 13 :=
  (z18 (z7 (z6 z126 (z4 (z3 z114 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z6 z126 (z4 (z1 (z5 z70 (z3 z114 (z0 (z8 z39 (z11 z66
  z159)) z23))) (z5 z70 (z2 (z3 z114 (z0 (z8 z39 (z10 (z11 z158 z159) z118)) z23)) z146))) (z1 (z3 z14 (z0 (z11 z66 z109) z23)) z35)))) (z9 z329 (z7 (z6
  z126 (z4 (z3 z114 (z0 (z8 (z31 z207 (z27 (z53 (.S 7 5 0xba540) (z87 z194 z454)) z69)) (z10 z45 z118)) z23)) (z1 (z5 z329 (z2 z46 z55)) z35))) (z6 z126 (z4
  (z1 (z5 z70 (z3 z114 (z0 (z8 (z31 z207 (z27 (z53 (.S 7 5 0xba540) (z97 z177 z453)) z69)) (z11 z66 z159)) z23))) (z5 z70 (.H 2922509219660))) (z1 (z3 z14
  (z0 (z11 z66 z109) z23)) z35))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case257 : Valid 0x1018801010c08c00901c4052186 0x1700f807c03e01e00700ec0b3f637f2fe2bfa9e78 := ⟨t257, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t258 : Tree 13 :=
  (z18 (z9 (z7 (z6 z126 (z4 (z3 z99 (z0 (z8 z39 (z10 z45 z118)) z23)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z6 z126 (z4 (z1 (z5 z36 (z2 z61 z55)) (z2 z61 z146))
  (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z390) z23))) z35)))) (z6 z126 (z4 (z1 (z5 z36 (z3 (z0 (z8 z39 (z11 z90 z159)) (z11 z90 z327)) (z0 (z8 z39 z528) z23))) (z3
  (z0 z14 z254) (z0 (z8 z39 z528) z23))) (z1 (z5 z36 z424) z35)))) (z9 z329 (z7 (z6 z126 (z4 (z1 (z2 z46 (z3 (z0 (z10 z45 z127) (z11 z90 z327)) (z0 (z10 z45
  z538) z23))) (z5 (z2 z329 (z3 (z0 z14 z254) (z8 z329 z465))) z576)) (z5 z329 z415))) (z6 z126 (z4 (z1 (z5 (z2 (z3 (z11 z90 (z31 z141 (z27 (z97 z177 z342)
  z69))) (z8 z329 z465)) (z3 (z0 (z8 (z10 z14 z127) (z11 z90 (.H 625576080932))) (z11 z90 z417)) (z0 (z11 z66 z341) z23))) (z3 (z0 (z8 z14 (z11 z90 z159))
  (z8 (z10 (.P 0xcb9a658713042 0xcb9a658713042) z180) (.H 3086589228992))) (z0 (z8 (z10 (z31 z76 (z53 (.P 0xc9ba658713042 0xca9b658713042) (.H
  3295934467712))) z460) z465) z23))) (z5 (z2 z329 z146) z576)) (z5 z329 z415))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case258 : Valid 0x1008801000c08c00901c4052186 0x1700f807c03e01e01700ec1b3f637f2fe2bfa9e78 := ⟨t258, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t259 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z40 (z19 (.P 0xcba8659731402 0xcba6958724031) (z38 z13 (z17 z64 (z15 z51 (z22 z51 (z12 (.P 0xcb9865a731402 0xcb6a958724031) (z29
  z37 (z28 z48 (z26 (z9 (z4 z83 (z1 (z3 z86 (z0 (z11 z66 z109) z23)) z35)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93)) (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 (z2
  z61 z55)) (z2 z61 z392)) (z1 (z5 z36 (z2 z46 z55)) z35))) (z4 (z1 z13 z360) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z390) z23))) z35))) (z7 (z6 z80 (z4 z13 (z1
  (z5 z36 z475) z35))) z93)) (z9 (z7 (z6 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253) z23))) (z5 (z3 z14 (z8 (.S 7 5 0xa9840) z465)) z415)) (z4 (z1 (z5 z13 (z2
  z61 z55)) (z2 z61 z392)) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z359) z23))) z35))) (z6 (z4 (z1 z13 z360) (z5 (z2 z120 z195) z415)) (.H 2689870648256))) (z7 (z4
  z13 (z1 (z2 z46 z91) z35)) z93)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case259 : Valid 0x8801000c08c00901c4052086 0x1f007006c0321630f286283a8178 := ⟨t259, by decide +kernel⟩

def t260 : Tree 13 :=
  z157
theorem case260 : Valid 0x4008001000c08c00905c4052006 0x7806c03206307282281a80f8 := ⟨t260, by decide +kernel⟩

def t261 : Tree 13 :=
  z30
theorem case261 : Valid 0x2008001000c08c00901c4252006 0x4007806c03206307286281a80f8 := ⟨t261, by decide +kernel⟩

def t262 : Tree 13 :=
  z30
theorem case262 : Valid 0x8008001000c08c08901c4052006 0x6007806c03206307286283a80f8 := ⟨t262, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t263 : Tree 13 :=
  (z57 (.P 0xcba9657831402 0xcba9568724031) (z24 z89 (z25 z40 (z33 z40 (z19 z470 (z38 (z17 z64 (z15 z51 (z22 z51 (z12 z422 (z29 (z21 z85 (z20 z65 (z32 z65
  (z43 z142 (z28 z48 (z26 (z18 (z9 (z6 z104 (z31 z138 (z27 (z53 z115 z529) z69))) (z7 (z6 z104 (z4 (z1 (z5 z70 (z2 z46 z55)) (z0 (z8 z39 (z10 z45 z118))
  (z11 z95 z139))) (z1 (z5 z36 (z2 z46 z55)) (z0 z14 (z11 z95 z139))))) z93)) (z9 (z7 z30 (z6 z104 z385)) (z6 z104 z361))) (z9 z30 (z6 z104 z154))))))))
  (z28 z48 (z26 (z18 (z9 (z6 z104 (z3 z86 (z0 (z8 z39 z357) z23))) (z6 z104 (z3 (z8 z111 z357) (z0 (z8 z39 (.H 205017029756)) z23)))) (z9 (z7 z30 (z6 z104
  z385)) (z6 z104 z361))) (z9 z30 (z6 z104 z154))))))))) (z28 z48 (z26 (z18 (z9 (z6 z104 (z4 z83 (z1 (z5 z36 z224) z35))) (z6 z104 (z4 (z5 z70 z224) (z1 (z5
  z36 (.H 204983017532)) z35)))) (z9 (z7 z30 (z6 z104 z385)) (z6 z104 z361))) (z9 z30 (z6 z104 z154))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case263 : Valid 0x10008001000c18c00901c4052006 0xe007806c0320630f286283a80f8 := ⟨t263, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t264 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z40 (z19 z13 (z38 (z17 z64 (z15 z51 (z22 z51 (z12 z37 (z29 z160 (z21 z85 (z20 z65 (z32 z65 (z43 z320 (z28 z48 (z26 (z18 (z9 (z7 (z6
  z94 (z3 z86 (z0 (z8 z39 (z10 z45 z118)) z23))) (z6 z94 (z1 (z5 z36 (z2 z75 z55)) (z2 z75 z146)))) (z7 (z6 z80 (z3 (z8 z111 (z31 z264 (z27 (z53 z115 (.H
  3342531175778)) z69))) (z0 (z8 z39 (z10 z45 z118)) z23))) (z1 z13 (z2 z75 z146)))) (z9 (z7 (z2 z75 (z3 z86 (z0 (z10 z45 z127) z23))) (z1 (z2 z75 (z3 z86
  (z0 (z11 z66 z341) z23))) (z2 z75 z146))) (z7 (z2 z75 (z3 (z0 (z10 z45 z127) (z8 z111 (.G 5 0xa7630))) (z0 (z10 z45 z127) z23))) (z1 z13 (z2 z75 z146)))))
  (z18 (z9 (z7 (z6 z80 (z1 (z5 z36 (z2 z75 z55)) (z2 z75 (z3 (z0 (z8 z39 (z10 z113 z118)) (z10 z113 z526)) (z0 (z8 z39 z103) z23))))) (z1 (z5 z36 (z2 z75
  (z3 (z0 (z8 z39 (z10 z113 (.H 625581748664))) (z10 z113 z180)) (z0 (z8 z39 z103) z23)))) (z2 z75 z146))) (z7 (z6 z80 (z4 z13 (z2 z75 z539))) (z1 z13 (z2
  z75 z146)))) z122)))))))))))) (z17 z64 (z15 z51 (z22 z51 (z12 z37 (z29 z14 (z28 z48 (z26 (z18 (z4 (z5 z70 (z3 z114 (z0 (z8 z39 z326) z23))) (z1 (z5 z36
  (z3 z14 (z0 (z8 z39 (.H 204986796668)) z23))) z35)) (z4 (z1 (z5 z70 (z3 z114 (z0 (z11 z66 z589) z23))) (z5 z70 (.G 5 0x97630))) (z1 (z3 z14 (z0 (z11 z66
  z109) z23)) z35))) (z18 (z4 (z1 (z5 z36 (z3 (z0 (z8 z39 z326) (z11 z90 z327)) (z0 (z8 z39 z103) z23))) (z3 (z0 z14 z254) (z0 (z8 z39 z103) z23))) (z1 (z5
  z36 z116) z35)) z122)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case264 : Valid 0x1008001000c08c00901c4052106 0x1e007806c0321630f286283a80f8 := ⟨t264, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t265 : Tree 13 :=
  (z24 z89 (z25 z40 (z33 z40 (z19 z13 (z38 z13 (z28 z48 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z224) z35))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z425) z35)))
  z93)) (z9 (z7 (z6 z94 (z4 z83 (z1 (z2 z46 z590) z35))) (z6 z94 z385)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93))) (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 z224)
  (z2 z61 z392)) (z1 (z5 z36 z116) z35))) (z4 (z1 z13 z360) (z1 (z5 z36 z116) z35))) (z7 (z6 z80 z154) z93)) z122))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case265 : Valid 0x8001000c08c00901c4052006 0x1f007806c0321630f286283a81f8 := ⟨t265, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t266 : Tree 13 :=
  (z50 z157 (z44 z30 (z49 z30 (z34 z30 (z57 (z24 z89 (z25 z40 (z33 z40 (z19 z40 (z38 z171 (z17 z64 (z15 z51 (z22 z51 (z12 z51 (z29 z260 (z28 z48 (z26 (z18
  (z6 z126 (z4 (z5 z70 z179) (z1 (z5 z36 z179) z35))) (z7 (z6 z126 (z4 (z5 z70 z179) (z1 (z2 z46 z414) z35))) (z6 z126 z283))) (z18 (z6 z126 (z1 (z5 z36
  z179) (z3 (z0 z14 z254) (z0 (z8 z39 z600) z23)))) (z7 z30 (z6 z126 z283))))))))))))))) (z24 z89 (z25 z40 (z33 z40 (z19 z40 (z38 z13 (z17 z64 (z15 z51 (z22
  z51 (z12 z51 (z29 z37 (z28 z48 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z179) z35))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z179) z35))) z93)) (z9 (z7 (z6 z94
  (z4 z83 (z1 (z2 z46 z414) z35))) (z6 z94 z283)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93))) (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 z179) (z2 z61 z392)) (z1
  (z5 z36 z179) z35))) (z4 (z1 z13 z360) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z390) z23))) z35))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z475) z35))) z93)) (z9 (z7 (z4
  (z2 z61 (z3 z99 (z0 (z10 z45 z253) z23))) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z359) z23))) z35)) (z6 (z4 (z1 z13 z360) (z5 (z2 z120 z195) z415)) z283)) (z7
  (z4 z13 (z1 (z2 z46 z91) z35)) z93))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case266 : Valid 0x801000c00c00901c4052086 0xf006c0320e307282281a8078 := ⟨t266, by decide +kernel⟩

def t267 : Tree 13 :=
  (z50 z157 (z44 z30 (z49 z30 (z34 z30 (z57 z30 (z24 z89 (z25 z40 (z33 z40 (z19 z40 (z38 z40 (z28 z48 (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z265) z35)))
  (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z425) z35))) z93)) (z9 (z7 z30 (.H 2711914543590)) (z7 (z4 z13 (z1 (z2 z46 z91) z35)) z93))) (z18 (z9 z30 (z7 (z6 z80
  z154) z93)) z122)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case267 : Valid 0x1000c00c00901c4052006 0xf806c0320e307282281a80f8 := ⟨t267, by decide +kernel⟩

def t268 : Tree 13 :=
  z301
theorem case268 : Valid 0x800c00c00900c40d2006 0x100320230128128028038 := ⟨t268, by decide +kernel⟩

def t269 : Tree 13 :=
  (.T 3 4 6)
theorem case269 : Valid 0x6000c04c02900c4052006 0x1803202301281280a8038 := ⟨t269, by decide +kernel⟩

def t270 : Tree 13 :=
  z74
theorem case270 : Valid 0x2002400c00c02902c4052046 0x5803206301281280a8038 := ⟨t270, by decide +kernel⟩

def t271 : Tree 13 :=
  z128
theorem case271 : Valid 0x1002400c00c02900c4152046 0x2005803206301283280a8038 := ⟨t271, by decide +kernel⟩

def t272 : Tree 13 :=
  (.P 0xcba9857642301 0xcba9865742301)
theorem case272 : Valid 0x4002400c00c06900c4052046 0x3005803206301283281a8038 := ⟨t272, by decide +kernel⟩

def t273 : Tree 13 :=
  z673
theorem case273 : Valid 0x8802400c08c02900c40520c6 0x7005803206305283281a8038 := ⟨t273, by decide +kernel⟩

def t274 : Tree 13 :=
  z67
theorem case274 : Valid 0x4008002400c08c02904c4052046 0x7805803206305283281a80b8 := ⟨t274, by decide +kernel⟩

def t275 : Tree 13 :=
  z236
theorem case275 : Valid 0x2008002400c08c02900c4252046 0x4007805803206305287281a80b8 := ⟨t275, by decide +kernel⟩

def t276 : Tree 13 :=
  z674
theorem case276 : Valid 0x8008002400c08c0a900c4052046 0x6007805803206305287283a80b8 := ⟨t276, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t277 : Tree 13 :=
  (z57 z601 (z24 z73 (z25 z217 (z33 z602 (z19 z470 (z38 z603 (z17 z92 (z15 z211 (z22 z604 (z12 z422 (z29 z605 (z21 z130 (z20 z268 (z32 z606 (z43 z607 (z71
  z181 (z62 z284 (z72 z608 (z108 z609 (z28 (z26 (z18 z205 (z7 (z4 z182 (z1 (.S 6 5 0x98530) (z5 (z3 z256 (z0 (.S 6 5 0xa8530) (z8 (z11 z155 z109) z250)))
  z225))) (z6 z104 z129))) (z9 z30 (z6 z104 z154))) (z26 (z18 (z9 (z6 z104 (z4 z83 (z1 (z5 z36 z224) (z3 z86 (z0 z14 z304))))) (z7 z285 (z6 z104 (z4 (z5 z70
  z224) (z1 z285 (z3 z14 (z0 z610 z304))))))) (z9 (z7 z30 (z6 z104 z129)) (z7 (z6 z104 (z4 (z5 z70 z224) (z1 z675 (z3 z14 (z0 (.P 0xcb9a785642301
  0xcb9a785642301) z304))))) (z6 z104 z129)))) (z9 z30 (z6 z104 z154)))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case277 : Valid 0x10008002400c18c02900c4052046 0xe00780580320630d287283a80b8 := ⟨t277, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t278 : Tree 13 :=
  (z57 z601 (z24 z73 (z25 z217 (z33 z602 (z19 z13 (z38 z603 (z17 z92 (z15 z211 (z22 z604 (z12 z37 (z29 z605 (z21 z130 (z20 z268 (z32 z606 (z43 z607 (z71
  z181 (z62 z284 (z72 z608 (z108 z609 (z28 (z26 (z18 z205 (z9 z218 (z7 (z4 z182 (z1 (.S 6 5 0x98530) (z5 (z3 z256 (z0 (.S 6 5 0xa8530) (z8 (z11 z155 z109)
  z250))) z225))) (z6 (z4 z182 (z1 z13 (z5 (z2 z120 z91) z225))) z129)))) (z18 z285 (z9 (z7 z161 (z6 (z4 z269 (z1 (z3 z237 (z0 (.S 6 5 0xa9530) (z8 (z10
  z102 z426) z103))) (z5 (z2 z120 z286) z116))) z129)) (z6 (z4 z13 (z5 (z2 z120 z91) z116)) z154)))) (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z224) (z3 z86
  (z0 z14 z304))))) (z7 z285 (z4 z13 (z1 z540 z476)))) (z9 (z7 (z6 z94 (z4 z83 (z1 (z2 z46 z590) (z3 z86 (z0 z14 z304))))) (z6 z94 z129)) (z7 (z6 (z4 z13
  (z1 (z2 z46 z91) (z5 (z2 z120 z91) z225))) (z4 z13 (z1 (z5 z13 z425) (z3 z37 (z0 z14 z304))))) (z4 z13 (z1 z13 z476))))) (z18 z285 (z9 (z7 (z6 (z4 (z2 z61
  (z3 z99 (z8 (z10 z102 z253) z103))) (z1 z285 (z3 z14 (z0 z610 z304)))) (z4 (z1 (z5 z540 z224) (z2 z61 z541)) (z1 z285 (z3 z14 (z0 z610 z304))))) (z6 (z4
  (z1 z13 (z2 z61 z286)) (z1 (z5 (z3 z14 (z0 (.P 0xcb8a975642301 0xcb98a75642301) (z8 (z10 z102 z426) z103))) z116) (z5 (z2 z120 z286) z116))) z129)) (z7
  z285 (z4 z13 (z1 z540 z476))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case278 : Valid 0x8002400c08c02900c4052046 0x1e00780580321630d287283a80b8 := ⟨t278, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t279 : Tree 13 :=
  (z101 z673 (z50 z67 (z44 z236 (z49 z674 (z34 z30 (z57 z601 (z24 z73 (z25 z217 (z33 z602 (z19 z40 (z38 z603 (z17 z92 (z15 z211 (z22 z604 (z12 z51 (z29 z605
  (z21 z130 (z20 z268 (z32 z606 (z43 z607 (z71 z181 (z62 z284 (z72 z608 (z108 z609 (z28 (z26 (z18 z205 (z9 z218 (z7 (z4 z182 (z1 (.S 6 5 0x98530) (z5 (z3
  z256 (z0 (.S 6 5 0xa8530) (z8 (z11 z155 z109) z250))) z225))) (z6 (z4 z182 (z1 z13 (z5 (z2 z120 z91) z225))) z129)))) (z9 z30 (z6 (z4 z40 (z5 (z2 z120
  z91) z116)) z154))) (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z265) (z3 z86 (z0 z14 z304))))) (z7 z285 (z4 z13 (z1 z540 z476)))) (z9 (z7 z30 (z6 z94
  z129)) (z7 (z4 z13 (z1 (.P 0xcba7985642301 0xcba8795642301) (z3 z37 (z0 (.P 0xcb97a85642301 0xcb8a795642301) z304)))) (z4 z13 (z1 z13 z476))))) (z18 z285
  (z9 z30 (z7 z675 (.H 2711880534282))))))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case279 : Valid 0x2400c00c02900c4052046 0xf00580320e305283281a8038 := ⟨t279, by decide +kernel⟩

def t280 : Tree 13 :=
  z74
theorem case280 : Valid 0x2002000c00c02902c4052006 0x5c03206301281280a8078 := ⟨t280, by decide +kernel⟩

def t281 : Tree 13 :=
  z128
theorem case281 : Valid 0x1002000c00c02900c4152006 0x2005c03206301283280a8078 := ⟨t281, by decide +kernel⟩

def t282 : Tree 13 :=
  z259
theorem case282 : Valid 0xc002000c08c06900c4052006 0x3005c03206301283281a8078 := ⟨t282, by decide +kernel⟩

def t283 : Tree 13 :=
  (.P 0xcba9856742301 0xcba9856742301)
theorem case283 : Valid 0x4802000c00c06900c4052086 0xb005c0320e301283281a8078 := ⟨t283, by decide +kernel⟩

def t284 : Tree 13 :=
  z67
theorem case284 : Valid 0x4004002000c00c06904c4052006 0xb805c0320e301283281a80f8 := ⟨t284, by decide +kernel⟩

def t285 : Tree 13 :=
  z236
theorem case285 : Valid 0x2004002000c00c06900c4252006 0x400b805c0320e301287281a80f8 := ⟨t285, by decide +kernel⟩

def t286 : Tree 13 :=
  (.S 3 5 0x87641)
theorem case286 : Valid 0x8004002000c00c0e900c4052006 0x600b805c0320e301287283a80f8 := ⟨t286, by decide +kernel⟩

def t287 : Tree 13 :=
  z236
theorem case287 : Valid 0x11004002000c10c06900c4052106 0xe00b805c0320e309287283a80f8 := ⟨t287, by decide +kernel⟩

def t288 : Tree 13 :=
  z73
theorem case288 : Valid 0x8010004002000c10c06908c4052006 0xf00b805c0320e309287283a81f8 := ⟨t288, by decide +kernel⟩

def t289 : Tree 13 :=
  z217
theorem case289 : Valid 0x4010004002000c10c06900c4452006 0x800f00b805c0320e30928f283a81f8 := ⟨t289, by decide +kernel⟩

def t290 : Tree 13 :=
  (.S 3 5 0x97641)
theorem case290 : Valid 0x10010004002000c10c16900c4052006 0xc00f00b805c0320e30928f287a81f8 := ⟨t290, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t291 : Tree 13 :=
  (z38 z670 (z17 z92 (z15 z211 (z22 z477 (z12 z421 (z29 (z21 z130 (z20 z268 (z32 (.S 3 5 0xb7641) (z16 z352 (z43 (z28 (z26 (z9 z218 (z4 z182 (z2 z60 z91)))
  (z18 z147 (z9 (z7 z161 (z6 (z1 (z2 z60 (z3 z237 (z0 (z8 (z10 z102 (z11 z66 z135)) (z31 (.S 5 5 0xb8621) (z27 (z53 z76 (.H 3341310739672)) (z53 (z87 z196
  (.G 5 0xb8621)) (.G 5 0xb7621))))) (z8 (z10 z102 z426) z250)))) (z2 z60 z286)) z129)) (z4 z13 (z2 z60 z91))))) (z26 z74 (z18 z147 z106))) (z28 (z26 (z9
  z218 (z4 z182 (z2 z60 z91))) (z18 z147 (z9 (z7 z161 (z6 (z4 z269 (z2 z60 (z31 (.S 5 5 0xb8621) (z53 (z87 z196 (.H 205052931872)) z537)))) z129)) (z4 z13
  (z2 z60 z91))))) (z26 z74 (z18 z147 z106)))))))) (z21 z130 (z20 z268 (z32 (.S 3 5 0xb7641) (z16 z352 (z71 z181 (z62 z284 (z72 (.S 3 5 0xc7641) (z58 (.S 4
  5 0xc9832) (z28 (z26 (z9 z218 (z4 z182 (z2 z60 z91))) (z18 z147 (z9 (z7 z161 (z6 (z4 z269 (z2 z60 (z3 z237 (z8 (z10 z102 (.H 205018919648)) z199))))
  z129)) (z4 (.P 0xcba7689534120 0xcba6798534120) (z2 z60 z91))))) (z26 z74 (z18 z147 z106)))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case291 : Valid 0x20010004002000c30c06900c4052006 0x1c00f00b805c0320e31928f287a81f8 := ⟨t291, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t292 : Tree 13 :=
  (z38 (z17 z92 (z15 z211 (z22 z477 (z12 z14 (z29 (z32 (.S 3 5 0xb7641) (z16 z78 (z43 z142 (z28 (z26 (z18 z147 (z9 z218 (z7 (z4 z182 (z1 (z2 z46 (z3 z256
  (z11 z95 z471))) (z0 z14 (z11 z95 (.G 5 0xa9621))))) (z6 z74 z129)))) (z18 z147 (z9 (z7 z161 (z6 (z4 z269 (z5 (z2 z120 (z3 z237 (z8 (z10 z102 (z11 z95
  z135)) (z11 z95 (.H 2911634313880))))) (z3 z237 (z0 (z8 z14 z598) (z8 (z10 z102 z426) z250))))) z129)) (z7 (z4 (z31 (.S 5 5 0xb9621) (z27 (z87 z194 z474)
  (.H 205049350410))) (z1 (z2 z46 (z3 z14 (z11 z95 z471))) (z0 z14 (z11 z95 (.G 5 0xa9621))))) (z6 (z4 (z1 z200 (z5 (z2 z120 z286) z225)) (z5 (z2 z120 (z3
  z14 (z8 (z10 z102 z343) (z11 z95 (.H 2911634313880))))) (z3 z14 (z0 (z8 z14 z598) (z8 (z10 z102 z426) z250))))) z129))))) (z26 z74 (z18 z147 z106))))))
  (z28 (z26 (z18 z147 (z9 z218 (z7 (z3 z256 (z0 (z10 z45 z176) z427)) (z6 z74 z129)))) (z18 z147 (z9 (z7 z161 (z6 (z4 z269 (z1 (z5 (z2 z120 (z3 z237 (z0 (z8
  (z10 z102 (z11 z66 z135)) z199) z478))) (z3 z237 (z0 (z11 z66 z459) z478))) (z5 (z2 z120 z286) z225))) z129)) (z7 (z3 (z0 z330 z427) (z0 (z10 z45 z176)
  z478)) (z6 (z3 (z0 z330 z427) (z8 (z10 z102 z176) z199)) z129))))) (z26 z74 (z18 z147 z106)))))))) (z22 z477 (z12 z14 (z29 z14 (z28 (z26 (z18 z147 (z9
  z218 (z7 (z4 z182 (z1 (z2 z46 z91) z362)) (z6 z74 z129)))) (z18 z147 (z9 (z7 z161 (z6 (z4 z269 (z5 (z2 z120 (z3 z237 (z8 (z10 z102 z359) z199))) z193))
  z129)) (z7 (z4 (z1 z200 z362) (z1 (z2 z46 z91) (.H 204981325962))) (z6 (z4 (z1 z200 z362) (z5 (z2 z120 z91) z193)) z129))))) (z26 z74 (z18 z147
  z106)))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case292 : Valid 0x10004002000c10c06900c4052006 0x3c00f00b805c0322e31928f287a81f8 := ⟨t292, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t293 : Tree 13 :=
  (z57 (z24 z73 (z25 z217 (z33 (.S 3 5 0x97641) (z19 z13 (z38 (z17 z92 (z15 z211 (z22 z477 (z12 z37 (z29 z160 (z28 (z26 (z18 z147 (z7 (z2 z75 (z0 (z10 z45
  z127) z427)) (z6 z74 z129))) (z18 z147 (z9 (z7 z161 (z6 (z2 z75 (z3 z237 (z8 (z10 z102 z127) z199))) z129)) (z7 (z2 z75 (z3 (z0 z330 z427) (z0 (z10 z45
  z127) z478))) (z1 z13 (z2 z75 z286)))))) (z26 z74 (z18 z147 z106)))))))) (z17 z92 (z15 z211 (z22 z477 (z12 z37 (z29 z14 (z28 (z26 (z18 z147 (z9 z218 (z7
  (z4 z182 (z1 (z2 z46 (z3 z256 (z0 (z10 z45 z328) z427))) z362)) (z6 z74 z129)))) (z18 z147 (z9 (z7 z161 (z6 (z4 z269 (z5 (z2 z120 (z3 z237 (z8 (z10 z102
  z127) z199))) z193)) z129)) (z7 (z4 (z1 z200 z362) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z328) z478))) (.H 204981325962))) (z6 (z4 (z1 z200 z362) (z5 (z2 z120
  (z3 z14 (z8 (z10 z102 z328) z199))) z193)) z129))))) (z26 z74 (z18 z147 z106))))))))))))) (z24 z73 (z25 z217 (z33 (.S 3 5 0x97641) (z19 z13 (z38 z13 (z28
  (z26 (z18 z147 (z9 z218 (z7 (z4 z182 (z1 (z2 z46 z91) z362)) z542))) (z18 z147 (z9 (z7 z161 z542) (z7 (z4 z13 (z1 (z2 z46 z91) (.H 204981325962))) (.H
  204947313738))))) (z26 z74 (z18 z147 z106)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case293 : Valid 0x4002000c00c06900c4052006 0x1e00b805c0321e309287283a80f8 := ⟨t293, by decide +kernel⟩

def t294 : Tree 13 :=
  z128
theorem case294 : Valid 0x8802000c08c02900c4052086 0x7005c03206305283281a8078 := ⟨t294, by decide +kernel⟩

def t295 : Tree 13 :=
  z67
theorem case295 : Valid 0x4008002000c08c02904c4052006 0x7805c03206305283281a80f8 := ⟨t295, by decide +kernel⟩

def t296 : Tree 13 :=
  z236
theorem case296 : Valid 0x2008002000c08c02900c4252006 0x4007805c03206305287281a80f8 := ⟨t296, by decide +kernel⟩

def t297 : Tree 13 :=
  z30
theorem case297 : Valid 0x8008002000c08c0a900c4052006 0x6007805c03206305287283a80f8 := ⟨t297, by decide +kernel⟩

def t298 : Tree 13 :=
  z676
theorem case298 : Valid 0x10008002000c18c02900c4052006 0xe007805c0320630d287283a80f8 := ⟨t298, by decide +kernel⟩

def t299 : Tree 13 :=
  z73
theorem case299 : Valid 0x8001008002000c08c02908c4052106 0x1e007805c0321630d287283a80f8 := ⟨t299, by decide +kernel⟩

def t300 : Tree 13 :=
  z217
theorem case300 : Valid 0x4001008002000c08c02900c4452106 0x801e007805c0321630d28f283a80f8 := ⟨t300, by decide +kernel⟩

def t301 : Tree 13 :=
  z40
theorem case301 : Valid 0x10001008002000c08c12900c4052106 0xc01e007805c0321630d28f287a80f8 := ⟨t301, by decide +kernel⟩

def t302 : Tree 13 :=
  z611
theorem case302 : Valid 0x20001008002000c28c02900c4052106 0x1c01e007805c0321631d28f287a80f8 := ⟨t302, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t303 : Tree 13 :=
  (z17 z92 (z15 z211 (z22 z51 (z12 z543 (z29 z160 (z21 z130 (z20 z268 (z32 z65 (z16 z612 (z71 z181 (z62 z284 (z72 z144 (z58 z613 (z28 (z26 (z18 z205 (z9
  z218 (z7 (z6 (z2 z75 (z0 (z10 z45 z127) (z8 (z10 z102 z127) z250))) (z1 (z5 z13 (z2 z75 z55)) (z2 z75 z541))) (z6 z128 z129)))) (z18 (z9 (z7 z161 (z6 (z3
  z237 (z0 (z8 z39 z103) (z8 (z10 z102 z426) z103))) (z1 (z5 z36 (z2 z75 z55)) (z2 z75 z286)))) (z7 (z6 z80 (z4 z13 (z2 z75 z539))) (z1 z13 (z2 z75 z286))))
  (z9 (z7 z161 (z6 (z2 z75 (z3 z237 (z8 (z10 z102 z127) z103))) z129)) (z6 (z2 z75 (z3 (z0 z330 (z8 (z10 z102 z127) z250)) (z8 (z10 z102 z127) z103))) (z4
  z13 (z1 (z5 z13 z424) (z2 z75 z541))))))) (z26 z128 (z18 (z9 (z7 (z6 z80 (z1 (z5 z36 (z2 z75 z55)) (z2 z75 (z3 (z0 (z8 z39 (z10 z113 z118)) (z10 z113 (.H
  624357308924))) (z0 (z8 z39 z103) z54))))) (z6 z128 (z1 (z5 z36 (z2 z75 z55)) (z5 z128 (.H 624321406808))))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z424) (z2 z75
  (.H 2702221050712))))) (z4 z13 (z1 z13 (.H 2922518225560))))) (z9 (z7 (z2 z75 (z3 (z10 z113 z127) (z0 (z10 z45 z127) z54))) (z6 z128 z129)) (z7 (z6 (z4
  z13 (z1 (z5 (z2 z75 (z0 (z10 z45 z127) (z8 z128 z250))) (z2 z75 (.H 2714461450634))) (z5 z128 z225))) (z4 z13 (z1 (z5 z222 z424) (z2 z75 z541)))) (z6 z128
  z129)))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case303 : Valid 0x2001008002000c08c02900c4052306 0x3c01e007805c0323631d28f287a80f8 := ⟨t303, by decide +kernel⟩

def t304 : Tree 13 :=
  z92
theorem case304 : Valid 0x10000001008002000c08c02910c4052106 0x3e01e007805c0323631d28f287a82f8 := ⟨t304, by decide +kernel⟩

def t305 : Tree 13 :=
  z211
theorem case305 : Valid 0x8000001008002000c08c02900c4852106 0x1003e01e007805c0323631d29f287a82f8 := ⟨t305, by decide +kernel⟩

def t306 : Tree 13 :=
  z51
theorem case306 : Valid 0x20000001008002000c08c22900c4052106 0x1803e01e007805c0323631d29f28fa82f8 := ⟨t306, by decide +kernel⟩

def t307 : Tree 13 :=
  z543
theorem case307 : Valid 0x40000001008002000c48c02900c4052106 0x3803e01e007805c0323633d29f28fa82f8 := ⟨t307, by decide +kernel⟩

def t308 : Tree 13 :=
  z14
theorem case308 : Valid 0x4000001008002000c08c02900c4052506 0x7803e01e007805c0327633d29f28fa82f8 := ⟨t308, by decide +kernel⟩

def t309 : Tree 13 :=
  z130
theorem case309 : Valid 0x20000000001008002000c08c02920c4052106 0x7c03e01e007805c0327633d29f28fa86f8 := ⟨t309, by decide +kernel⟩

def t310 : Tree 13 :=
  z268
theorem case310 : Valid 0x10000000001008002000c08c02900c5052106 0x2007c03e01e007805c0327633d2bf28fa86f8 := ⟨t310, by decide +kernel⟩

def t311 : Tree 13 :=
  z65
theorem case311 : Valid 0x40000000001008002000c08c42900c4052106 0x3007c03e01e007805c0327633d2bf29fa86f8 := ⟨t311, by decide +kernel⟩

def t312 : Tree 13 :=
  z612
theorem case312 : Valid 0x80000000001008002000c88c02900c4052106 0x7007c03e01e007805c0327637d2bf29fa86f8 := ⟨t312, by decide +kernel⟩

def t313 : Tree 13 :=
  z181
theorem case313 : Valid 0x40000000000001008002000c08c02940c4052106 0xf007c03e01e007805c032f637d2bf29fa86f8 := ⟨t313, by decide +kernel⟩

def t314 : Tree 13 :=
  z284
theorem case314 : Valid 0x20000000000001008002000c08c02900c6052106 0x400f007c03e01e007805c032f637d2ff29fa86f8 := ⟨t314, by decide +kernel⟩

def t315 : Tree 13 :=
  z144
theorem case315 : Valid 0x80000000000001008002000c08c82900c4052106 0x600f007c03e01e007805c032f637d2ff2bfa86f8 := ⟨t315, by decide +kernel⟩

def t316 : Tree 13 :=
  z613
theorem case316 : Valid 0x100000000000001008002000d08c02900c4052106 0xe00f007c03e01e007805c032f63fd2ff2bfa86f8 := ⟨t316, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t317 : Tree 13 :=
  (z26 (z18 z205 (z9 z218 (z7 (z6 (z4 z182 (z1 (z5 (z2 z46 (z3 z256 (z0 (z10 z45 z328) (z8 z128 z250)))) (z2 z46 (z3 z256 (z0 (z8 z14 (.H 204986796668)) (z8
  (z10 z102 z328) z250))))) (z5 z128 z225))) (z4 z182 (z1 (z5 (z2 z46 (z3 z256 (z0 (z10 z45 z328) (z8 (z11 z155 z109) z250)))) (z2 z46 z55)) (z3 z256 (z0
  z14 z305))))) (z6 z128 z129)))) (z18 (z4 (z1 z200 (z3 (.S 5 5 0xa9621) (z0 (z8 z39 z103) z393))) (z1 (z5 z36 z116) (z3 z14 (z0 z14 z305)))) (z9 (z7 z161
  (z6 (z4 z269 (z5 (z2 z120 (z3 z237 (z8 (z10 z102 z127) z103))) z116)) z129)) (z7 (z6 (z4 (z1 z200 (z5 (z2 z120 (z0 (z10 z45 z127) z393)) z225)) (z1 (z2
  z46 (z3 z14 (z8 (z10 z102 z328) z103))) (z3 z14 (z0 z14 z305)))) (z4 (z1 z200 (z3 (.S 5 5 0xa9621) (z0 (z10 z45 z538) z393))) (z1 (z2 z46 z539) (z3 z14
  (z0 z14 z305))))) (z6 (z4 (z1 z200 (z5 (z2 z120 z286) z225)) (z5 (z2 z120 (z3 z14 (z8 (z10 z102 z328) z103))) z116)) z129)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case317 : Valid 0x100800a008c08c02900c4052106 0x1e00f007c03e01e007805c033f63fd2ff2bfa86f8 := ⟨t317, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t318 : Tree 13 :=
  (z26 z128 (z18 (z7 (z6 z80 (z1 (z5 z36 (z2 z46 z55)) (z3 (z0 z14 z393) (z0 (z8 z39 z103) z54)))) (z6 z128 (z4 (z1 (z5 z36 (z3 (z0 (z8 z39 z326) (z11 z90
  (.H 2900614350064))) (z0 (z8 z39 z103) z54))) (z5 z128 (.H 624321406808))) (z1 (z5 z36 z116) z77)))) (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z127) z54)))
  (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z127) z54))) z77)) (z6 z128 z129)) (z7 (z6 (z1 (z5 (z2 z46 (z0 (z10 z45 z127) (z8 z128 z250))) (z2 z46 (z3 (z0 (z8 z14
  z326) (z8 (z10 z102 z127) z250)) (z0 (z10 z45 z127) z54)))) (z5 z128 z225)) (z4 (z1 (z2 z46 (z3 (z0 (z10 z45 z127) (z11 z90 (.H 2900614350064))) (z0 (z10
  z45 z538) z54))) (z3 (z0 z14 z393) (z0 (z10 z45 z538) z54))) (z1 (z2 z46 z539) z77))) (z6 z128 z129)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case318 : Valid 0x1008002000c08c02900c4052106 0x1e00f007c03e01e00780dc0b3f63fd2ff2bfa86f8 := ⟨t318, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t319 : Tree 13 :=
  (z24 z73 (z25 z217 (z33 z40 (z19 z611 (z38 z13 (z17 z92 (z15 z211 (z22 z51 (z12 z543 (z29 z37 (z21 z130 (z20 z268 (z32 z65 (z16 z612 (z71 z181 (z62 z284
  (z72 z144 (z58 z613 (z28 (z26 (z18 z205 (z9 z218 (z7 (z6 (z4 z182 (z1 (z2 z46 z91) (z5 z128 z225))) (z4 z182 (z1 (z5 z13 z425) (z3 z256 (z0 z14 z305)))))
  (z6 z128 z129)))) (z18 (z9 (z7 z161 (z4 z269 (z1 (z5 z36 z116) z479))) (z7 (z6 z80 z154) (z4 z13 (z1 z13 z480)))) (z9 (z7 z161 (z6 (z4 z269 (z5 (z2 z120
  (.H 2900546325616)) z116)) z129)) (z6 (z4 z13 (z5 (z2 z120 z91) z116)) z154)))) (z26 z128 (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 z224) (z2 z61 (.H
  2702221047472))) (z1 (z5 z36 z116) z77))) (z4 (z1 z13 z479) (z1 (z5 z36 z116) z77))) (z7 (z6 z80 z154) z79)) (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45
  z253) z54))) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z359) z54))) z77)) (z6 z128 z129)) (z7 (z4 z222 (z1 (z2 z46 z91) z77)) z79)))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case319 : Valid 0x8002000c08c02900c4052006 0x1f007805c0321630d287283a81f8 := ⟨t319, by decide +kernel⟩

def t320 : Tree 13 :=
  z67
theorem case320 : Valid 0x4000802000c00c02904c4052086 0xf005c0320e305283281a8078 := ⟨t320, by decide +kernel⟩

def t321 : Tree 13 :=
  z236
theorem case321 : Valid 0x2000802000c00c02900c4252086 0x400f005c0320e305287281a8078 := ⟨t321, by decide +kernel⟩

def t322 : Tree 13 :=
  z30
theorem case322 : Valid 0x8000802000c00c0a900c4052086 0x600f005c0320e305287283a8078 := ⟨t322, by decide +kernel⟩

def t323 : Tree 13 :=
  z30
theorem case323 : Valid 0x10000802000c10c02900c4052086 0xe00f005c0320e30d287283a8078 := ⟨t323, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t324 : Tree 13 :=
  (z24 z73 (z25 z217 (z33 z40 (z19 z40 (z38 z171 (z17 z92 (z15 z211 (z22 z51 (z12 z51 (z29 z260 (z28 (z26 (z18 z205 (z7 (z6 z126 (z4 z182 (z1 (z2 z46 z414)
  (z3 z256 (z0 z14 z305))))) (z6 z126 z129))) (z18 (z6 z126 (z4 (z1 z200 (z0 (z8 z39 z600) z393)) (z1 (z5 z36 z179) (z3 z14 (z0 z14 z305))))) (z7 z30 (z6
  z126 z129)))) (z26 (z18 (z6 z126 (z4 (z5 z70 z179) (z1 (z5 z36 z179) z77))) (z7 (z6 z126 (z4 (z5 z70 z179) (z1 (z2 z46 z414) z77))) (z6 z126 z129))) (z18
  (z6 z126 (z1 (z5 z36 z179) (z3 (z0 z14 z393) (z0 (z8 z39 z600) z54)))) (z9 z30 (z7 z30 (.H 2713138974616))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case324 : Valid 0x1000802000c00c02900c4052186 0x1e00f005c0321e30d287283a8078 := ⟨t324, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t325 : Tree 13 :=
  (z24 z73 (z25 z217 (z33 z40 (z19 z40 (z38 z13 (z17 z92 (z15 z211 (z22 z51 (z12 z51 (z29 z37 (z28 (z26 (z18 z205 (z9 z218 (z7 (z6 (z4 z182 (z1 (z2 z46 z91)
  (z5 (z2 z120 z91) z225))) (z4 z182 (z1 (z5 z13 z179) (z3 z256 (z0 z14 z305))))) (z4 z182 (z1 z13 z480))))) (z18 (z9 (z7 z161 (z4 z269 (z1 (z5 z36 (z3 z237
  (z0 (z8 z39 z390) (.H 3120877512688)))) z479))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z475) (z3 z37 (z0 z14 z305))))) (z4 z13 (z1 z13 z480)))) (z9 (z7 z161 (z6
  (z4 z269 (z5 (z2 z120 (.H 2900546325616)) (z3 z237 (z0 (z8 z14 z390) (.H 3120877512688))))) z129)) (z7 (z6 (z4 z13 (z1 (z2 z46 z91) (z5 (z2 z120 z91)
  z225))) (z4 z13 (z1 (z5 z13 z475) (z3 z37 (z0 z14 z305))))) (z4 z13 (z1 z13 z480)))))) (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z179) z77))) (z7 (z6 z80
  (z4 z13 (z1 (z5 z36 z179) z77))) z79)) (z9 (z7 (z6 z94 (z4 z83 (z1 (z2 z46 z414) z77))) (z6 z94 z129)) (z7 (z4 z13 (z1 (z2 z46 z91) z77)) z79))) (z18 (z9
  (z7 (z6 z80 (z4 (z1 (z5 z36 z179) (z2 z61 (.H 2702221047472))) (z1 (z5 z36 z179) z77))) (z4 (z1 z13 z479) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 z390) z54)))
  z77))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z475) z77))) z79)) (z9 (z7 (z4 (z2 z61 (z3 z99 (z0 (z10 z45 z253) z54))) (z1 (z2 z46 (z3 z14 (z0 (z10 z45 z359)
  z54))) z77)) (z6 (z4 (z1 z13 z479) (z5 (z2 z120 (.H 204979437042)) (.H 2900512316632))) z129)) (z7 (z4 z13 (z1 (z2 z46 z91) z77)) z79)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case325 : Valid 0x802000c00c02900c4052086 0x1f00f005c0321e30d287283a8178 := ⟨t325, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t326 : Tree 13 :=
  (z50 z67 (z44 z236 (z49 z30 (z34 z30 (z57 z30 (z24 z73 (z25 z217 (z33 z40 (z19 z40 (z38 z40 (z28 (z26 (z18 z205 (z9 z218 (z7 (z4 z182 (z1 (z2 z46 z91)
  z362)) z542))) (z18 (z9 z30 (z7 (z6 z80 z154) (z4 z40 (z1 z13 z480)))) (z9 z30 (z7 z30 (.H 204915191082))))) (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36
  z265) z77))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36 z425) z77))) z79)) (z9 (z7 z30 z542) (z7 (z4 z13 (z1 (z2 z46 z91) z77)) z79))) (z18 (z9 z30 (z7 (z6 z80 z154)
  z79)) z106)))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case326 : Valid 0x2000c00c02900c4052006 0xf805c0320e305283281a80f8 := ⟨t326, by decide +kernel⟩

def t327 : Tree 13 :=
  z301
theorem case327 : Valid 0x4000c04c00900c4052006 0x3803202303281280a8038 := ⟨t327, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t328 : Tree 13 :=
  (z96 z74 (z81 z128 (z82 z74 (z59 z128 (z101 (z50 z67 (z44 z236 (z49 z67 (z34 z236 (z57 z363 (z24 z73 (z25 z217 (z33 z73 (z19 z217 (z38 (.S 0 5 0x97621)
  (z17 z92 (z15 z211 (z22 z92 (z12 z211 (z29 (.S 0 5 0xa7621) (z28 (z18 (.T 0 6 7) (z9 (z7 z161 z364) (z7 (z4 z13 (z1 (z2 z46 z91) z481)) z364))) (z26 z74
  (z18 (.T 0 6 7) (z9 (z7 (z6 (z4 (z2 z61 (z0 (z10 z45 z253) (.H 3109849599212))) (z1 (z2 z46 (z3 (.P 0xcb9a867543210 0xcb9a867543210) (z0 (z10 z45 z359)
  (.H 3109849599212)))) z481)) (.H 2702145070124)) z364) (z7 (z4 z13 (z1 (z2 z46 z91) z481)) z364)))))))))))))))))))) (z50 z67 (z44 z236 (z49 z67 (z34 z236
  (z57 z30 (z24 z73 (z25 z217 (z33 z73 (z19 z217 (z38 z40 (z17 z92 (z15 z211 (z22 z92 (z12 z211 (z29 z51 (z21 z130 (z20 z268 (z32 z130 (z16 z268 (z71 z181
  (z62 z284 (z72 z181 (z58 z284 (z28 (z26 (z18 z205 (z9 z218 (z7 (z4 z182 (z1 (z2 z46 z91) z481)) z364))) (z18 (z9 z30 (z7 (z6 z80 z154) (z1 z517 (.H
  2922510269420)))) (z7 z246 z364))) (z26 (z18 (z9 (z6 z94 (z4 z83 (z1 (z5 z36 z265) (z3 z86 (z0 z14 (.H 3130635058748)))))) (z7 (z6 z80 (z4 z13 (z1 (z5 z36
  z425) (z3 z37 (z0 (.P 0xcb9a876534120 0xcb9a876534120) (.H 3130635058748)))))) (z4 z13 (z1 z13 (.H 2921255807804))))) (z9 (z7 z30 z364) (z7 (z4 z13 (z1
  (z2 z46 z91) z481)) z364))) (z18 (z9 z30 (z7 (z6 z80 z154) (z4 z40 (z1 z517 (.H 2921255807804))))) (z9 z30 (z7 z30 (.H
  2711876556860))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case328 : Valid 0x400c00c00900c4052046 0x7803206303281280a8038 := ⟨t328, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t329 : Tree 13 :=
  (z96 z74 (z81 z128 (z82 z74 (z59 z128 (z101 z74 (z50 z67 (z44 z236 (z49 z67 (z34 z236 (z57 z67 (z24 z73 (z25 z217 (z33 z73 (z19 z217 (z38 z73 (z17 z92
  (z15 z211 (z22 z92 (z12 z211 (z21 z130 (z20 z268 (z32 z130 (z16 z268 (z71 z181 (z62 z284 (z72 z181 (z58 z284 (z28 (z26 (z18 z205 (z9 z218 (z7 (z4 z182 (z1
  (z2 z46 z91) (.H 2910269857184))) z482))) (z18 (z9 z246 (z7 (z6 z80 z154) (z4 z412 (z1 z13 (.H 204950894552))))) (z9 z246 (z7 z246 (.H 204914992760)))))
  (z26 z128 (z18 (z9 z236 (z7 (z6 z80 z154) z93)) z122))))))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case329 : Valid 0xc00c00900c4052006 0x7c03206303281280a8078 := ⟨t329, by decide +kernel⟩

def t330 : Tree 13 :=
  (.P 0xcba9876510324 0xcba9876502143)
theorem case330 : Valid 0x1800c01900c4012006 0x40030028028068018 := ⟨t330, by decide +kernel⟩

def t331 : Tree 13 :=
  z402
theorem case331 : Valid 0x2802c00900c4012006 0x140030128028068018 := ⟨t331, by decide +kernel⟩

def t332 : Tree 13 :=
  z278
theorem case332 : Valid 0xa00c00900c4012026 0x340230128028068018 := ⟨t332, by decide +kernel⟩

def t333 : Tree 13 :=
  z47
theorem case333 : Valid 0x1800800c00901c4092006 0x360230128028068038 := ⟨t333, by decide +kernel⟩

def t334 : Tree 13 :=
  z614
theorem case334 : Valid 0x3000800c02901c4012006 0x803602301280280e8038 := ⟨t334, by decide +kernel⟩

def t335 : Tree 13 :=
  z406
theorem case335 : Valid 0x5000804c00901c4012006 0x2803602303280280e8038 := ⟨t335, by decide +kernel⟩

def t336 : Tree 13 :=
  z189
theorem case336 : Valid 0x1400800c00901c4012046 0x6803606303280280e8038 := ⟨t336, by decide +kernel⟩

def t337 : Tree 13 :=
  z335
theorem case337 : Valid 0x2001000800c00903c4012006 0x6c03606303280280e8078 := ⟨t337, by decide +kernel⟩

def t338 : Tree 13 :=
  z206
theorem case338 : Valid 0x5001000800c04901c4112006 0x2006c03606303282280e8078 := ⟨t338, by decide +kernel⟩

def t339 : Tree 13 :=
  (.P 0xcba9865720413 0xcba9857620413)
theorem case339 : Valid 0x9001000808c00901c4112006 0x6006c03606307282280e8078 := ⟨t339, by decide +kernel⟩

def t340 : Tree 13 :=
  z257
theorem case340 : Valid 0x1801000800c00901c4112086 0xe006c0360e307282280e8078 := ⟨t340, by decide +kernel⟩

def t341 : Tree 13 :=
  z157
theorem case341 : Valid 0x4001001000800c00905c4112006 0xe806c0360e307282280e80f8 := ⟨t341, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t342 : Tree 13 :=
  (z49 z186 (z34 (.P 0xcba9765820413 0xcba9587620413) (z57 z258 (z24 z89 (z25 z311 (z33 (z19 z235 (z38 z544 (z17 z64 (z15 z293 (z22 (z12 z287 (z29 z615 (z28
  z48 (z26 (z18 (z9 (z6 z238 (z4 (z5 z70 (z2 z61 z535)) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 (.H 1880020139258)) z54))) z77))) (z7 z47 z93)) (z9 (z7 z261 (z6
  z238 z385)) (z6 z238 z361))) (z18 z47 z122))))) (z12 (z29 z616 (z21 z85 (z20 z312 (z32 z76 (z16 (.P 0xc9ba658734120 0xca9b658734120) (z71 z151 (z62 z483
  (z72 z351 (z58 (.P 0xb9ca658734120 0xac9b658734120) (z28 z48 (z26 (z18 (z9 (z6 z238 (z4 (z5 z70 (z2 z61 z535)) (z1 (z31 (z53 z339 (z87 z297 (.G 5
  0xb8732))) (z27 (z97 z177 (.G 5 0xb9541)) (.G 5 0xb6541))) z77))) (z7 z47 z93)) (z9 z617 (z6 z238 z361))) (z18 z47 z122)))))))))))) (z28 z48 (z26 (z18 (z9
  (z6 z238 (z4 (z5 z70 (z2 z61 z535)) (z1 (z3 (z8 z111 (z10 z113 z388)) (z0 (z11 z66 (.G 5 0xa9541)) z484)) z77))) (z7 z47 z93)) (z9 (z7 z30 (z6 z238 z385))
  (z6 z238 z361))) (z18 z47 z122))))))))) (z19 z545 (z38 (z17 z64 (z15 z293 (z22 z14 (z12 z617 (z29 (z21 z85 (z20 z312 (z32 z78 (z16 z677 (z71 z151 (z62
  z483 (z72 z202 (z58 (.P 0xba9c658734120 0x9cba658734120) (z28 z48 (z26 (z18 (z9 (z6 z238 (z4 (z5 z70 (z2 z61 z197)) (z3 z14 (z11 z95 (.G 5 0xa9541)))))
  (z7 z47 z93)) (z9 z678 (z6 z238 z361))) (z18 z47 z122))))))))))) (z28 z48 (z26 (z6 z238 (z3 (z8 z111 (.H 3119683120352)) z288)) (z18 z47 z122)))))))) (z28
  z48 (z26 (z6 z238 (z4 (z5 z70 z265) z331)) (z18 z47 z122)))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case342 : Valid 0x2001001000800c00901c4312006 0x400e806c0360e307286280e80f8 := ⟨t342, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t343 : Tree 13 :=
  (z34 z214 (z57 z679 (z24 z89 (z25 z13 (z33 (.P 0xcba7659810324 0xcba6598702143) (z19 (z38 z618 (z17 z64 (z15 z37 (z22 z680 (z12 (z29 z616 (z28 z48 (z26
  (z18 (z9 (z6 z94 (z4 (z5 z70 (z2 z61 (z3 (z8 z111 (z10 z113 z619)) (z0 (z8 z39 (z11 z110 z418)) z23)))) (z1 (z5 z36 (z3 z14 (z0 (z8 z39 (.H
  1462486088452)) z23))) z35))) (z7 z47 z79)) (z9 (z7 (z6 z94 (z4 (z5 z70 (z2 z61 (z3 (z8 z111 (z10 z113 z619)) (z0 (z10 z45 (z11 z110 z135)) z23)))) (z3
  z14 (z11 z110 z109)))) (z6 z94 z178)) (z7 (z4 (z1 (z5 z70 (z2 z46 (z3 (z8 z111 (z11 z110 z418)) (z0 (z10 z45 (z11 z110 z135)) z23)))) (z5 z70 (.G 5
  0x97630))) (z3 z14 (z11 z110 z109))) z79))) (z18 z47 z122)))) (z29 (z21 z85 (z20 z56 (z32 (.P 0xca9765b810324 0xc6ba598702143) (z16 z76 (z43 (.P
  0xc76598ba24031 0xc6587ba931402) (z62 z125 (z72 (.P 0xba9765c810324 0x6cba598702143) (z58 z351 (z108 (.P 0xb76598ca24031 0x6c587ba931402) (z28 z48 (z26
  (z18 (z9 (z6 z94 (z31 (z53 z339 (z87 z297 (.G 5 0xb8740))) (.H 3295938441894))) (z7 z47 z79)) (z9 (z7 z681 (z6 z94 z178)) (z7 (z4 (z5 z70 (z3 (z8 z111
  (z11 z90 z216)) (z0 (z10 z45 (.G 5 0xa8541)) z484))) (z1 (z2 z46 (z27 (z87 z194 (z97 z177 z508)) (.H 3284952493542))) z35)) z79))) (z18 z47
  z122)))))))))))) (z28 z48 (z26 (z9 (z6 z94 (z3 (z8 z111 (z10 z113 (.G 5 0xa8740))) z288)) (z7 (z4 (z5 z70 (z3 (z8 z111 (z11 z90 z418)) z288)) (z1 (z2 z46
  (z0 (z10 z45 (z11 z66 z135)) (.H 3086593203174))) z35)) z79)) (z18 z47 z122))))))))) (z38 z485 (z17 z64 (z15 z37 (z22 z680 (z12 z14 (z29 z681 (z28 z48
  (z26 (z4 (z5 z70 (z3 (z8 z111 z534) z288)) z331) (z18 z47 z122)))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case343 : Valid 0x8001001000800c08901c4112006 0x600e806c0360e307286282e80f8 := ⟨t343, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t344 : Tree 13 :=
  (z57 z546 (z24 z89 (z25 z13 (z33 z13 (z19 (z38 z618 (z17 z64 (z15 z37 (z22 z37 (z12 z421 (z29 (.P 0xcb657a9831402 0xcb7658a924031) (z21 z85 (z32 z56 (z16
  z352 (z43 (.P 0xca657b9831402 0xc7b658a924031) (z71 z151 (z72 z125 (z58 (.S 4 5 0xc9832) (z108 (.P 0xba657c9831402 0x7cb658a924031) (z28 z48 (z26 (z18 (z9
  (z7 (z6 z94 (z4 (z5 z70 (z2 z60 z354)) (z1 z47 z35))) (z6 z94 (z4 (z1 z13 (z5 z70 (.H 1462450186984))) (z1 (z5 z36 (z2 z60 z354)) z35)))) (z7 z47 z93))
  (z9 (z6 z94 (z3 (z8 z111 (z10 z113 z486)) z288)) (z7 (z6 (.P 0xcba5679820413 0xcba6578920413) z361) z93))) (z18 z47 z122))))))))))))))))) (z38 (z17 z64
  (z15 z37 (z22 z37 (z12 (.P 0xcb6579a831402 0xcb6758a924031) (z29 (z28 z48 (z26 (z9 (z6 z94 (z4 (z5 z70 (z2 z61 z197)) (z3 z14 (z11 z95 (.G 5 0xa9541)))))
  (z7 (z4 (z1 (z5 z70 (z2 z46 (z3 (z8 z111 (z11 z95 z216)) (z0 (z10 z45 (z11 z95 z135)) z484)))) (z3 (z0 z14 (z11 z95 z139)) (z11 z95 (.H 626220818644))))
  (z1 (z2 z46 (z3 z14 (z0 (z10 z45 (.H 3131854563356)) z484))) z547)) z93)) (z18 z47 z122))) (z28 z48 (z26 (z9 (z6 z94 (z3 (z8 z111 (z10 z113 z486)) z288))
  (z7 (z4 (z5 z70 (z3 (z8 z111 (z11 z90 z216)) z288)) (z1 (z2 z46 (z0 (z10 z45 (z11 z66 z135)) (.H 3086593203174))) z547)) z93)) (z18 z47 z122)))))))) (z17
  z64 (z15 z37 (z22 z37 (z12 z14 (z29 z14 (z28 z48 (z26 (z4 (z5 z70 (z3 (z8 z111 z534) z288)) z331) (z18 z47 z122))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case344 : Valid 0x10001001000810c00901c4112006 0xe00e806c0360e30f286282e80f8 := ⟨t344, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t345 : Tree 13 :=
  (z57 (z24 z89 (z25 z13 (z33 z13 (z19 z13 (z38 (z17 z64 (z15 z37 (z22 z37 (z12 (.P 0xcb657a9813042 0xcb7658a913042) (z29 z160 (z28 z48 (z26 (z9 (z6 z94 (z3
  (z8 z111 (z10 z113 z388)) z288)) (z4 z13 (z2 z75 (.G 5 0x98541)))) (z18 z47 z122)))))))) (z17 z64 (z15 z37 (z22 z37 (z12 z37 (z29 z14 (z28 z48 (z26 (z4
  (z5 z70 (z3 (z8 z111 z534) z288)) z331) (z18 z47 z122))))))))))))) (z24 z89 (z25 z13 (z33 z13 (z19 z13 (z38 z13 (z28 z48 (z26 (z9 (z6 z94 (z4 (z5 z70
  z265) z331)) z620) (z18 z47 z122)))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case345 : Valid 0x1001000800c00901c4112006 0x1e00e806c0361e30f286282e80f8 := ⟨t345, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t346 : Tree 13 :=
  (z82 z682 (z59 (z101 z683 (z50 z157 (z44 z30 (z49 z485 (z34 (z57 z546 (z24 z89 (z25 z40 (z33 z487 (z19 z470 (z38 (.P 0xcba6598731402 0xcba7659824031) (z28
  z48 (z26 (z6 z104 (z4 (z5 z70 z224) z331)) (z18 z47 z122))))))))) (z57 (z24 z89 (z25 z40 (z33 z487 (z19 z671 (z38 z473 (z17 z64 (z15 z51 (z22 (.P
  0xcb987a6501234 0xcb7a986501234) (z12 z672 (z29 (.P 0xcb9657a813042 0xcb6a579813042) (z28 z48 (z26 (z4 (z5 z70 (z3 (z8 z111 z326) z288)) z331) (z18 z47
  z122))))))))))))) (z24 z89 (z25 z40 (z33 z487 (z19 z13 (z38 z13 (z28 z48 (z26 (z9 (z6 z94 (z4 (z5 z70 z224) z331)) z620) (z18 z47 z122)))))))))))))) (z101
  z682 (z50 z157 (z44 z30 (z49 z485 (z34 z30 (z57 z485 (z24 z89 (z25 z40 (z33 z487 (z19 z40 (z38 z487 (z28 z48 (z26 (z9 (z6 z94 (z4 (z5 z70 z265) z331))
  z620) (.H 2502501280422))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case346 : Valid 0x1000800c00901c4012006 0x3006c03606303282281e8078 := ⟨t346, by decide +kernel⟩

def t347 : Tree 13 :=
  z294
theorem case347 : Valid 0x2800800c02900c4092006 0x100360230128128068038 := ⟨t347, by decide +kernel⟩

def t348 : Tree 13 :=
  z548
theorem case348 : Valid 0x4800804c00900c4092006 0x300360230328128068038 := ⟨t348, by decide +kernel⟩

def t349 : Tree 13 :=
  z295
theorem case349 : Valid 0xc00800c00900c4092046 0x700360630328128068038 := ⟨t349, by decide +kernel⟩

def t350 : Tree 13 :=
  z74
theorem case350 : Valid 0x2000800800c00902c4092006 0x740360630328128068078 := ⟨t350, by decide +kernel⟩

def t351 : Tree 13 :=
  z621
theorem case351 : Valid 0x1000800800c00900c4192006 0x200740360630328328068078 := ⟨t351, by decide +kernel⟩

def t352 : Tree 13 :=
  z259
theorem case352 : Valid 0xc000800808c04900c4092006 0x300740360630328328168078 := ⟨t352, by decide +kernel⟩

def t353 : Tree 13 :=
  z684
theorem case353 : Valid 0x4800800800c04900c4092086 0xb00740360e30328328168078 := ⟨t353, by decide +kernel⟩

def t354 : Tree 13 :=
  z67
theorem case354 : Valid 0x4004000800800c04904c4092006 0xb80740360e303283281680f8 := ⟨t354, by decide +kernel⟩

def t355 : Tree 13 :=
  z365
theorem case355 : Valid 0x2004000800800c04900c4292006 0x400b80740360e303287281680f8 := ⟨t355, by decide +kernel⟩

def t356 : Tree 13 :=
  z208
theorem case356 : Valid 0x8004000800800c0c900c4092006 0x600b80740360e303287283680f8 := ⟨t356, by decide +kernel⟩

def t357 : Tree 13 :=
  z546
theorem case357 : Valid 0x11004000800810c04900c4092106 0xe00b80740360e30b287283680f8 := ⟨t357, by decide +kernel⟩

def t358 : Tree 13 :=
  z73
theorem case358 : Valid 0x8010004000800810c04908c4092006 0xf00b80740360e30b287283681f8 := ⟨t358, by decide +kernel⟩

def t359 : Tree 13 :=
  z270
theorem case359 : Valid 0x4010004000800810c04900c4492006 0x800f00b80740360e30b28f283681f8 := ⟨t359, by decide +kernel⟩

def t360 : Tree 13 :=
  z685
theorem case360 : Valid 0x10010004000800810c14900c4092006 0xc00f00b80740360e30b28f287681f8 := ⟨t360, by decide +kernel⟩

def t361 : Tree 13 :=
  z586
theorem case361 : Valid 0x20010004000800830c04900c4092006 0x1c00f00b80740360e31b28f287681f8 := ⟨t361, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t362 : Tree 13 :=
  (z17 z92 (z15 z366 (z22 z622 (z12 z599 (z29 (.P 0xcb8765a924031 0xcb65a98731402) (z21 z130 (z20 z488 (z32 z623 (z16 z686 (z43 (.P 0xca8765b924031
  0xc6b5a98731402) (z71 z181 (z62 z489 (z72 z624 (z58 z687 (z108 (.P 0xba8765c924031 0x6cb5a98731402) (z28 (z26 (z18 z205 (z3 (z0 z330 (z8 z111 z344)) (z31
  z76 (.H 3340018284198)))) (z18 (z9 (z7 z161 (z4 (z1 z200 (z2 z61 z394)) (z1 z167 (z5 (z2 (.P 0xcba6587924031 0xcba5769831402) z394) z367)))) (z7 z549 (z4
  (z1 z200 (z3 (z0 z330 (z11 z90 (.G 5 0xa9632))) (z0 (z8 z39 z199) (.H 205017029432)))) (z1 (z5 z36 z367) (z5 (z2 z578 z394) z367))))) (z9 z167 (z7 z549
  (z4 (z1 z200 (z5 z625 (z2 (z3 (z0 z330 (z11 z90 (.G 5 0xa9632))) (z10 (z11 z158 (.H 624960478408)) z176)) z394))) (z1 z167 (z5 (z2 z578 z394) z367)))))))
  (z26 z688 (z18 (z9 (z7 z689 (z6 (z4 (z1 (z5 z36 (z2 z61 (z3 (z0 (z8 z39 (z10 z113 z463)) (z8 (.P 0xcba8967501234 0xcba8967501234) (.H 204879290586))) (z0
  z549 z23)))) (z2 z61 z394)) (z5 z625 z367)) (z4 (z1 z549 (z2 z61 z394)) (z5 z625 z367)))) (z7 z689 z93)) z106))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case362 : Valid 0x2010004000800810c04900c4092206 0x3c00f00b80740362e31b28f287681f8 := ⟨t362, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t363 : Tree 13 :=
  (z17 z92 (z15 z366 (z22 z622 (z12 z599 (z29 z14 (z21 z130 (z20 z488 (z32 z623 (z16 z686 (z71 z181 (z62 z489 (z72 z624 (z58 z687 (z28 (z26 (z18 z205 (z4
  (z1 z200 (z5 z70 z384)) (z3 z14 z550))) (z18 (z9 (z7 z161 (z4 (z1 z200 (z2 z61 z247)) (z3 z14 z550))) (z7 z167 (z4 (z1 z200 (z3 (z0 z330 z626) (z0 (z8 z39
  z199) (.H 205017029432)))) (z1 (z5 z36 z193) (.H 204983017208))))) (z9 z167 (z7 z167 (z4 (z1 z200 (z5 (z3 (z0 z330 z626) (z8 (z11 z155 (.H 2888369961702))
  z199)) z384)) (z1 z167 (.H 204983017208))))))) (z26 (z18 (z9 (z6 z94 (z4 (z5 z70 (z2 z61 z55)) (z3 z14 z550))) (z7 (z6 z80 (z4 (z1 (z5 z70 (z2 z46 z55))
  (z5 z70 (z3 (z0 z14 z626) (z0 (z8 z39 z345) z23)))) (z1 (z2 z46 z91) z35))) z93)) (z9 (z6 z94 (z4 (z5 z70 (z2 z61 z55)) (z3 z14 z550))) (z7 (z4 (z1 (z5
  z70 (z2 z46 (z3 (z8 z111 z345) (z0 z167 z23)))) (z5 z70 z384)) (z1 z167 z35)) z93))) (z18 (z9 (z7 z167 (z4 (z1 (z5 z36 (z2 z61 (z3 (z0 (z8 z39 z345) (z10
  z113 z512)) (z0 z167 z23)))) (z2 z61 z247)) (z1 z167 z35))) (z7 z167 z93)) z106))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case363 : Valid 0x10004000800810c04900c4092006 0x3e00f00b80740362e31b28f287683f8 := ⟨t363, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t364 : Tree 13 :=
  (z57 (.P 0xcba9685710324 0xcba9758602143) (z24 z73 (z25 z270 (z33 z685 (z19 z13 (z38 z688 (z15 z366 (z22 z622 (z12 z37 (z29 (.P 0xcb986a5710324
  0xcb7a958602143) (z20 z488 (z32 z623 (z16 z56 (z43 (.P 0xca986b5710324 0xc7ba958602143) (z62 z489 (z72 z624 (z58 z125 (z108 (.P 0xba986c5710324
  0x7cba958602143) (z28 (z26 (z18 z205 (z9 (z7 z161 (z6 z94 z178)) (z4 z13 z289))) (z18 (z9 (z7 z161 (z4 (z1 z200 z428) (z1 (z5 z36 z193) z428))) (z4 z13
  z289)) (z9 (z7 z161 (z6 (z4 (z1 z200 z428) (z5 (z2 z120 z627) z193)) z178)) (z4 z13 z289)))) (z26 z628 (z18 (z9 (z7 (z6 z80 (z4 (z1 (z5 z36 z382) (z2 z61
  (.H 2700992642912))) (z1 (z5 z36 z193) z35))) (z6 z628 (.H 204879289938))) (z7 (z6 z80 z198) z93)) z106)))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case364 : Valid 0x4000800800c04900c4092006 0x1e00b80740361e30b287283680f8 := ⟨t364, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t365 : Tree 13 :=
  (z59 z172 (z101 (z50 z67 (z44 z365 (z49 z450 (z34 (.P 0xcba9567831402 0xcba9567824031) (z57 z669 (z24 z73 (z25 z270 (z33 (.P 0xcba8657942301
  0xcba5968742301) (z19 (.P 0xcba8567931402 0xcba5967824031) (z38 z594 (z17 z92 (z15 z366 (z22 (.P 0xcb98657a42301 0xcb5a968742301) (z12 (.P 0xcb98567a31402
  0xcb5a967824031) (z29 z667 (z21 z130 (z20 z488 (z32 (.P 0xca98657b42301 0xc5ba968742301) (z16 (.P 0xca98567b31402 0xc5ba967824031) (z71 z181 (z62 z489
  (z72 (.P 0xba98657c42301 0x5cba968742301) (z58 (.P 0xba98567c31402 0x5cba967824031) (z28 (z26 (z18 z205 (z9 (z7 z161 (z6 z94 z551)) (z4 z13 z289))) (z18
  z172 (z9 (z7 z161 (z6 (z4 (z1 z200 z428) (z5 (z2 z120 z627) z367)) z551)) (z4 z13 z289)))) (z26 (z18 (z9 (z7 (z6 z94 (z4 (z5 z70 z179) (z1 z172 z35))) (z6
  z94 (z4 (z1 z13 z428) (z1 (z5 z36 z179) z35)))) (z7 z172 z93)) (z9 (z7 (z6 z94 (z4 (z5 z70 z179) (z1 (z2 z46 z627) z35))) (z6 z94 z551)) (z4 z13 z289)))
  (z18 z172 (z9 (z7 (z4 (z1 (z2 z61 (z3 (z10 z113 z253) (z0 z172 z23))) (z2 z61 (.H 2700992642912))) (z1 z172 z35)) (z6 (z4 (z1 z13 z428) (z5 (z2 z120 z195)
  z367)) z551)) (z7 z172 z93)))))))))))))))))))))))))))) (z50 z67 (z44 z365 (z49 z30 (z34 z167 (z57 z30 (z24 z73 (z25 z270 (z33 z40 (z19 z690 (z38 z40 (z17
  z92 (z15 z366 (z22 z51 (z12 (.P 0xcb987a5634120 0xcb7a985634120) (z21 z130 (z20 z488 (z32 z65 (z16 (.P 0xca987b5634120 0xc7ba985634120) (z71 z181 (z62
  z489 (z72 z144 (z58 (.P 0xba987c5634120 0x7cba985634120) (z28 (z26 (z18 z205 (z9 (z7 z161 z482) (z4 z13 z289))) (z9 z30 z629)) (z26 (z18 (z9 (z7 (z6 z94
  (z4 (z5 z70 z265) (z1 z172 z35))) (z6 z94 (.H 2502599340320))) (z7 z172 z93)) (z9 (z7 z30 z482) (z4 z13 z289))) (z18 z172 z122)))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case365 : Valid 0x800800c00900c4092006 0x700740360630728328168078 := ⟨t365, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t366 : Tree 13 :=
  (z140 z614 (z123 (.B 0 6 z691 (z96 z74 (z81 z74 (z82 z692 (z59 z693 (z101 z693 (z50 z67 (z44 z67 (z49 z694 (z34 z695 (z57 z695 (z24 z73 (z25 z73 (z33 z696
  (z19 z697 (z38 z697 (z17 z92 (z22 z698 (z12 z699 (z29 z699 (z21 z130 (z32 z700 (z16 z701 (z43 z701 (z71 z181 (z72 z702 (z58 z703 (z108 z703 (z28 (z26 (z18
  z205 (z9 (z7 z161 (.H 2714359410722)) (z4 z13 z289))) (z9 z30 z629)) (z26 (z18 (z9 (z7 (z6 z94 (z4 (z5 z70 z265) (z1 z548 z35))) (z6 z94 (.H
  2505048184226))) (z7 z548 z93)) (z9 (z7 z30 (.H 2714359410722)) (z4 z13 z289))) (z18 z548 z122))))))))))))))))))))))))))))))) (.B 0 6 z704 (z96 z74 (z81
  z74 (z82 z692 (z59 z74 (z101 z705 (z50 z67 (z44 z67 (z49 z694 (z34 z67 (z57 z706 (z24 z73 (z25 z73 (z33 z696 (z19 z73 (z38 z707 (z15 z92 (z22 z698 (z12
  z92 (z29 z708 (z20 z130 (z32 z700 (z16 z130 (z43 z709 (z62 z181 (z72 z702 (z58 z181 (z108 z710 (z28 (z26 (z18 z205 (z9 (z7 z161 z482) (z4 z13 z289))) (z9
  z485 z629)) (z26 z628 (.H 2502501280422)))))))))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case366 : Valid 0x800c00900c4012006 0x1803602301281280e8038 := ⟨t366, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t367 : Tree 13 :=
  (.B 1 5 z301 (.B 3 5 z395 (.B 4 5 (.P 0xcba9876531402 0xcba9876524031) (.B 0 5 (.P 0xcba9876524031 0xcba9876531402) (.B 2 6 z47 (.B 1 6 z172 (z140 z285
  (z123 z691 (.B 0 6 z704 (z96 z170 (z81 z332 (z82 z684 (z59 z683 (z101 z705 (z50 z227 (z44 z490 (z49 z679 (z34 z546 (z57 z706 (z24 z292 (z25 z552 (z33 z544
  (z19 z618 (z38 z707 (z17 z379 (z15 z711 (z22 z615 (z12 z616 (z29 z708 (z21 z405 (z20 (.P 0xca98765b34120 0xc5ba987634120) (z32 (.P 0xca98765b42301
  0xc5ba987642301) (z16 (.P 0xca98765b31402 0xc5ba987624031) (z43 z709 (z71 (.P 0xba98765c43210 0x5cba987643210) (z62 (.P 0xba98765c34120 0x5cba987634120)
  (z72 (.P 0xba98765c42301 0x5cba987642301) (z58 (.P 0xba98765c31402 0x5cba987624031) (z108 z710 (z28 (z26 (z18 z205 (z9 (z7 z161 z482) (z4 (.P
  0xcba8976502143 0xcba8976510324) (.H 2921255805536)))) (z18 z614 (.H 2293186077152))) (z26 z74 (.H 2502497303648))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case367 : Valid 0xc0090044012006 0x800300280a8028018 := ⟨t367, by decide +kernel⟩

def t368 : Tree 13 :=
  (.B 3 5 (.T 1 3 5) (.B 4 5 z402 (.B 0 5 z310 z336)))
theorem case368 : Valid 0xc00400100c4052006 0xb00a8028028018 := ⟨t368, by decide +kernel⟩

def t369 : Tree 13 :=
  z402
theorem case369 : Valid 0x3802401100c4012006 0x400b00a8028068018 := ⟨t369, by decide +kernel⟩

def t370 : Tree 13 :=
  z278
theorem case370 : Valid 0x1a00401100c4012026 0x2402b00a8028068018 := ⟨t370, by decide +kernel⟩

def t371 : Tree 13 :=
  z47
theorem case371 : Valid 0x1801800401101c4092006 0x2602b00a8028068038 := ⟨t371, by decide +kernel⟩

def t372 : Tree 13 :=
  z406
theorem case372 : Valid 0x7001804403101c4012006 0x802602b00a80280e8038 := ⟨t372, by decide +kernel⟩

def t373 : Tree 13 :=
  z189
theorem case373 : Valid 0x3401800403101c4012046 0x4802606b00a80280e8038 := ⟨t373, by decide +kernel⟩

def t374 : Tree 13 :=
  z335
theorem case374 : Valid 0x2003001800403103c4012006 0x4c02606b00a80280e8078 := ⟨t374, by decide +kernel⟩

def t375 : Tree 13 :=
  z206
theorem case375 : Valid 0x5003001800407101c4112006 0x2004c02606b00a82280e8078 := ⟨t375, by decide +kernel⟩

def t376 : Tree 13 :=
  z257
theorem case376 : Valid 0x9803001808403101c4112086 0x6004c02606b04a82280e8078 := ⟨t376, by decide +kernel⟩

def t377 : Tree 13 :=
  z157
theorem case377 : Valid 0x4009003001808403105c4112006 0x6804c02606b04a82280e80f8 := ⟨t377, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t378 : Tree 13 :=
  (z49 z186 (z34 (z57 z258 (z24 z89 (z25 z311 (z33 (z19 (z38 (z17 z64 (z15 z293 (z22 (z12 (z32 (.S 3 6 0xba9651) (z16 z306 (z43 (z72 (.S 3 6 0xca9651) (z58
  z307 (z108 (.S 0 5 0xcb921) z168))) z105))) (z29 (z32 (.S 3 6 0xba9651) (z16 (z72 (.S 3 6 0xca9651) (z58 (.S 4 6 0xcb9872) (z108 (.S 0 5 0xca921) z168)))
  (z43 z142 z105))) (z28 z48 (z3 z491 (z0 z368 z54))))) (z12 z678 (z29 (z32 (.P 0xcab9785643210 0xcab9785643210) (z16 (.P 0xcab9567834120 0xcab9567834120)
  (z43 z142 z105))) z88))))) (z17 z64 (z15 z293 (z22 (z12 (z29 z299 (z21 z85 (z20 z312 (z32 (.S 3 6 0xba9651) (z16 z306 (z71 z151 (z62 z483 (z72 (.S 3 6
  0xca9651) (z58 z307 (z28 z48 (z26 (z18 (z9 (z31 (.S 5 5 0xb8732) (z27 (.B 5 12 (.S 5 5 0xc8732) (.B 6 12 (.S 6 5 0xcb732) (.G 5 0xc6541))) (.G 5
  0xb6541))) (z7 z47 (z4 z271 (z1 z272 (z2 z60 (z3 z491 (z0 z368 (z10 z173 (z11 (.T 3 9 10) (.G 6 0xa98650)))))))))) (z9 z545 (z6 z238 (z4 z271 (z1 z272 (z5
  z156 (z2 z60 (z3 z491 (z0 z368 (z8 z396 (z10 z173 (.H 3136189829114)))))))))))) (z18 z47 (z9 z30 (z7 z261 (z6 z238 (z4 z271 (z1 z272 (z5 z156 (z2 z60
  z429))))))))))))))))))) (z28 z48 (z3 z491 (z0 z368 z484)))) (z12 z545 (z29 (z32 z76 (z16 (.P 0xcab9658734120 0xcab9658734120) (z43 (z72 z351 (z58 (.P
  0xbac9658734120 0xacb9658734120) (z108 z323 z168))) z105))) z88)))))) (z28 z48 (z4 z271 (z1 z272 z547)))) (z19 z545 (z38 (z22 z14 (z12 z617 (z29 (z32 z78
  (z16 z677 (z43 z142 z105))) z88))) z100)))))) (z57 z258 z107)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case378 : Valid 0x2009003001808403101c4312006 0x4006804c02606b04a86280e80f8 := ⟨t378, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t379 : Tree 13 :=
  (z34 (z57 (z24 z89 (z25 z13 (z33 (z19 (z17 z64 (z15 z37 (z22 (.S 3 6 0xa98651) (z12 (z32 z553 (z16 z306 (z43 (z72 (.S 3 6 0xc98651) (z58 z307 (z108 z472
  z168))) z105))) (z29 (z32 z553 (z16 z492 (z43 z348 z105))) z88))))) (z38 (z22 (.S 3 6 0xa98651) (z12 (z32 z553 (z16 (z72 (.S 3 6 0xc98651) (z58 (.S 4 6
  0xcba872) (z108 (.S 0 5 0xc9821) z168))) (z43 z320 z105))) (z29 z160 z88))) (z28 z48 (z4 z271 (z1 z272 z77))))) (z19 (z17 z64 (z15 z37 (z22 z299 (z12 (z32
  z458 (z16 z306 (z43 (z72 (.P 0xba9c875643210 0x9cba875643210) (z58 z307 (z108 z472 z168))) z105))) (z29 (z32 z458 (z16 z492 (z43 z348 z105))) z88)))))
  (z38 (z22 z299 (z12 z299 (z29 z160 z88))) z100))))) (z24 z89 (z25 z13 (z33 (z19 (z17 z64 (z15 z37 (z22 (.S 3 6 0xa98651) (z12 (z2 z303 (z10 z173 (z11 z110
  z135))) (z29 (z32 z553 (z16 z76 (z43 (z72 (.S 3 6 0xc98651) (z58 z351 (z108 z323 z168))) z105))) z88))))) (z28 z48 (z4 z271 (z1 z272 z547)))) (z19 (z38
  (z17 z64 (z15 z37 (z22 z14 (z12 (z32 z78 (z16 z306 (z43 (z72 z202 (z58 z307 (z108 (.S 0 5 0xcb921) z168))) z105))) (z29 (z32 z78 (z16 z492 (z43 z142
  z105))) z88))))) (z17 z64 (z15 z37 (z22 z14 (z12 (z29 z299 (z6 z104 (z5 z156 (z2 z60 (z8 z396 (z10 z173 z619)))))) (z29 (z32 z78 (z16 z492 (z43 (z72 z202
  (z58 (.P 0xbac9875643210 0xacb9875643210) (z108 z323 z168))) z105))) z88)))))) (z38 (z22 z14 (z12 z299 (z29 (z32 z78 (z16 z458 (z43 z142 z105))) z88)))
  z100)))))) (z28 z48 (z9 z308 (z7 z150 (.G 5 0x86541)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case379 : Valid 0x800900300180840b101c4112006 0x6006804c02606b04a86282e80f8 := ⟨t379, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t380 : Tree 13 :=
  (z34 (z57 (z24 z89 (z25 z13 (z33 z13 (z19 (z17 z64 (z15 z37 (z22 z37 (z12 (z32 z56 (z16 z306 (z43 (z72 z125 (z58 z307 (z108 z472 z168))) z105))) (z29 (z32
  z56 (z16 z492 (z43 z348 z105))) z88))))) (z38 (z22 z37 (z12 z299 (z29 z160 z88))) z100))))) (z24 z89 (z25 z13 (z33 z13 (z19 (z38 z13 (z6 z104 (z5 z156 (z2
  z60 z354)))) (z38 (z22 z37 (z12 z299 (z29 (z32 z56 (z16 z458 (z43 z142 z105))) z88))) z100)))))) (z57 (z33 z13 (z19 z411 (z38 (z22 z37 (z12 z381 (z29 z160
  z88))) z100))) z107))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case380 : Valid 0x9003001808403101c4112006 0xe006804c02606b0ca86282e80f8 := ⟨t380, by decide +kernel⟩

def t381 : Tree 13 :=
  (z101 z257 z149)
theorem case381 : Valid 0x1003001800403101c4112006 0xe004c0260eb04a82280e8078 := ⟨t381, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t382 : Tree 13 :=
  (z82 (z59 (z50 z157 (z44 z30 (z49 (z34 (z24 z89 (z25 z40 (z33 z554 (z19 (z6 z63 (z5 z156 (z2 z60 z55))) (z38 (z22 z430 (z12 z14 (z29 (z32 z397 (z16 z78
  (z43 z142 z105))) z88))) z100))))) (z28 z48 (z9 z308 (z7 z150 (.G 5 0x86541))))) (z34 (z24 z89 (z25 z40 (z33 z13 (z19 (z6 z104 (z5 z156 (z2 z60 z55)))
  (z38 (z22 z37 (z12 z14 (z29 (z32 z56 (z16 z78 (z43 z142 z105))) z88))) z100))))) (z57 (z33 z13 (z19 z13 (z38 (z22 z37 (z12 z37 (z29 z160 z88))) z100)))
  z107))))) (z28 z48 (z26 z239 (z18 z147 (.G 5 0x76541))))) (z59 (z101 (z50 z157 (z44 z30 (z49 z30 (z34 (z24 z89 (z25 z40 (z33 z40 (z19 (z17 z64 (z15 z51
  (z22 z51 (z12 (z32 z65 (z16 z306 (z43 (z72 z144 (z58 z307 (z108 z493 z168))) z105))) (z29 (z32 z65 (z16 z76 (z43 z319 z105))) z88))))) (z38 (z22 z51 (z12
  z14 (z29 z263 z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 z171 z100))) z107))))) (z50 z157 (z44 z30 (z49 z30 (z34 (z57 z30 (z24 z89 (z25 z40 (z33 z40
  (z19 (z38 z40 (z6 z104 (z5 z156 z224))) (z38 (z22 z51 (z12 z14 (z29 (z32 z65 (z16 z78 (z43 z142 z105))) z88))) z100)))))) (z57 (z33 z40 (z19 z13 (z38 (z22
  z51 (z12 z37 (z29 z160 z88))) z100))) z107)))))) (z101 (z49 z30 (z34 z30 (z57 (z33 z40 (z19 z40 (z38 z171 z100))) z107))) z149)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case382 : Valid 0x3001800403101c4012006 0x3004c02606b00a82281e8078 := ⟨t382, by decide +kernel⟩

def t383 : Tree 13 :=
  (z123 z406 (.B 0 6 z189 z219))
theorem case383 : Valid 0x1001800401101c4012006 0x2802602b02a80280e8038 := ⟨t383, by decide +kernel⟩

def t384 : Tree 13 :=
  z294
theorem case384 : Valid 0x2801800403100c4092006 0x1002602b00a8128068038 := ⟨t384, by decide +kernel⟩

def t385 : Tree 13 :=
  z295
theorem case385 : Valid 0x4c01804401100c4092046 0x3002602b02a8128068038 := ⟨t385, by decide +kernel⟩

def t386 : Tree 13 :=
  z74
theorem case386 : Valid 0x2004801804401102c4092006 0x3402602b02a8128068078 := ⟨t386, by decide +kernel⟩

def t387 : Tree 13 :=
  z621
theorem case387 : Valid 0x1004801804401100c4192006 0x2003402602b02a8328068078 := ⟨t387, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t388 : Tree 13 :=
  (z50 z67 (z44 z365 (z49 (z34 (z24 z73 (z25 z270 (z33 (z17 z92 (z15 z366 (z22 (.S 3 6 0xa98751) (z12 (z32 (.S 3 6 0xb98751) (z16 (.S 4 6 0xba8762) (z43
  (z72 (.S 3 6 0xc98751) (z58 (.S 4 6 0xca8762) (z108 z493 z168))) z105))) (z29 (z32 (.S 3 6 0xb98751) (z16 z76 (z43 z319 z105))) z88))))) (z19 z172 (z38
  (z22 z14 (z12 z712 (z29 z263 z88))) z100))))) (z57 (z24 z73 (z25 z270 (z33 (z22 (.S 3 6 0xa98751) (z12 (z32 (.S 3 6 0xb98751) (z16 (z72 (.S 3 6 0xc98751)
  (z58 (.S 4 6 0xcba762) (z108 z449 z168))) (z43 z313 z105))) (z29 z260 z88))) (z19 (z22 z14 (z12 (z32 z78 (z16 (.S 4 6 0xba9762) (z43 z313 z105))) (z29
  z260 z88))) (z38 z171 z100))))) (z24 z73 (z25 z270 (z33 (z19 z13 (z38 z13 (z26 z239 (z9 z308 (z6 z63 (z4 z271 (z5 z369 (.H 2926145543688)))))))) (z19 (z22
  z14 (z12 z713 (z29 (z32 z78 (z16 z714 (z43 z319 z105))) z88))) (z38 (z22 z14 (z12 z14 (z29 z263 z88))) z100))))))) (z34 z172 (z57 (z33 z13 (z19 z715 (z38
  z171 z100))) z107)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case388 : Valid 0xc80480180c405100c4092086 0x3003402602b02a8328168078 := ⟨t388, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t389 : Tree 13 :=
  (z50 z67 (z44 z365 (z49 (z34 (z24 z73 (z25 z270 (z33 (z6 z63 (z5 z369 (z2 z303 z55))) (z19 z172 (z38 (z22 z14 (z12 z712 (z29 (z32 z78 (z16 (.P
  0xca9b875634120 0xc9ba875634120) (z43 z142 z105))) z88))) z100))))) (z57 (z24 z73 (z25 z270 (z33 (z19 z13 (z9 z308 (z4 z271 (z2 z303 (.G 5 0x98541)))))
  (z19 (z17 z92 (z15 z366 (z22 z14 (z12 (z32 z78 (z16 (.S 4 6 0xba9762) (z43 (z72 z202 (z58 (.S 4 6 0xca9762) (z108 z472 z168))) z105))) (z29 (z32 z78 (z16
  z76 (z43 z348 z105))) z88))))) (z38 (z22 z14 (z12 z14 (z29 z160 z88))) z100))))) (z24 z73 (z25 z270 (z33 (z19 z13 (z38 z13 (z26 z239 (z9 z308 (z6 z63 (z4
  z271 (z5 z369 (.H 2922550554928)))))))) (z19 (z22 z14 (z12 z713 (z29 (z32 z78 (z16 z714 (z43 (z72 z202 (z58 (.P 0xba8c975634120 0x9cb8a75634120) (z108
  z323 z168))) z105))) z88))) (z38 (z22 z14 (z12 z14 (z29 (z32 z78 (z16 z78 (z43 z142 z105))) z88))) z100))))))) (z34 z172 (z57 (z33 z13 (z19 z715 (z38 (z22
  z37 (z12 (.P 0xcb98a75634120 0xcb8a975634120) (z29 z160 z88))) z100))) z107)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case389 : Valid 0xc00480180c405100c4092006 0x3803402602b02a83281680f8 := ⟨t389, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t390 : Tree 13 :=
  (z101 (z50 z67 (z44 z365 (z49 (z34 z30 (z26 z239 (z9 z308 (z6 z63 (.G 5 0x87541))))) (z34 (z24 z73 (z25 z270 (z33 z13 (z19 (z17 z92 (z15 z366 (z22 z37
  (z12 (z32 z56 (z16 z555 (z43 (z72 z125 (z58 (.S 4 6 0xca9862) (z108 z493 z168))) z105))) (z29 (z32 z56 (z16 z76 (z43 z319 z105))) z88))))) (z38 (z22 z37
  (z12 z14 (z29 z263 z88))) z100))))) (z57 (z33 z13 (z19 z13 (z38 z171 z100))) z107))))) (z50 z67 (z44 z365 (z49 (z34 z30 (z57 z30 (z26 z239 (z9 z308 (z6
  z63 z198))))) (z34 (z33 z13 (z19 z569 (z38 (z22 z37 (z12 z657 (z29 (z32 z56 (z16 z658 (z43 z142 z105))) z88))) z100))) (z57 (z33 z13 (z19 z13 (z38 (z22
  z37 (z12 z37 (z29 z160 z88))) z100))) z107))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case390 : Valid 0x4004801804405100c4092006 0xb00340260ab02a8328168078 := ⟨t390, by decide +kernel⟩

def t391 : Tree 13 :=
  (z59 z172 (z101 (z49 z30 (z34 z167 (z57 (z33 z40 (z19 z690 (z38 z171 z100))) z107))) z149))
theorem case391 : Valid 0x4801804401100c4092006 0x7003402602b06a8328168078 := ⟨t391, by decide +kernel⟩

def t392 : Tree 13 :=
  (.B 0 6 z295 z219)
theorem case392 : Valid 0x801800401100c4092006 0x7002606b02a8128068038 := ⟨t392, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t393 : Tree 13 :=
  (z96 z74 (z81 z74 (z82 (z59 (z50 z67 (z44 z67 (z49 (z24 z73 (z25 z73 (z33 z554 (z19 (z17 z92 (z15 z92 (z22 z430 (z12 (z32 z397 (z16 (.S 4 6 0xba9762) (z43
  (z72 (.S 3 6 0xc87651) (z58 (.S 4 6 0xca9762) (z108 (.S 0 5 0xcb621) z168))) z105))) (z29 (z32 z397 (z16 z76 (z43 z431 z105))) z88))))) (z38 (z22 z430
  (z12 z14 (z29 z432 z88))) z100))))) (z34 (z24 z73 (z25 z73 (z33 z13 (z19 (z22 z37 (z12 z433 (z29 (z32 z56 (z16 z434 (z43 z431 z105))) z88))) (z38 (z22 z37
  (z12 z14 (z29 z432 z88))) z100))))) (z57 (z33 z13 (z19 z13 (z38 z494 z100))) z107))))) (z101 (z50 z67 (z44 z67 (z49 (z33 z554 (z19 (z22 z430 (z12 (z32
  z397 (z16 (z72 (.S 3 6 0xc87651) (z58 (.S 4 6 0xcba962) (z108 (.S 0 5 0xc7621) z168))) (z43 (.S 0 5 0xb7621) z105))) (z29 (.S 0 5 0xa7621) z88))) (z38 (.S
  0 5 0x97621) z100))) (z34 (z33 z13 (z19 (z22 z37 (z12 (z32 z56 (z16 z555 (z43 (.S 0 5 0xb7621) z105))) (z29 (.S 0 5 0xa7621) z88))) (z38 (.S 0 5 0x97621)
  z100))) (z57 z363 z107))))) (z50 z67 (z44 z67 (z49 (z34 z30 (z57 z30 (z28 z333 (z26 z239 (z18 z147 (z9 z308 (z7 z150 (.H 2716766292420)))))))) (z34 (z24
  z73 (z25 z73 (z33 z13 (z19 (z17 z92 (z15 z92 (z22 z37 (z12 (z32 z56 (z16 z555 (z43 (z72 z125 (z58 (.S 4 6 0xca9862) (z108 (.S 0 5 0xcb621) z168))) z105)))
  (z29 (z32 z56 (z16 z76 (z43 z431 z105))) z88))))) (z38 (z22 z37 (z12 z14 (z29 z432 z88))) z100))))) (z57 (z33 z13 (z19 z13 (z38 z494 z100))) z107)))))))
  (z59 (z50 z67 (z44 z67 (z49 z30 (z34 (z24 z73 (z25 z73 (z33 z40 (z19 (z22 z51 (z12 z433 (z29 (z32 z65 (z16 z434 (z43 z431 z105))) z88))) (z38 (z22 z51
  (z12 z14 (z29 z432 z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 z494 z100))) z107))))) (z101 (z49 z30 (z34 z30 (z57 z363 z107))) z149)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case393 : Valid 0x6401804403100c4012046 0x1802602b00a81280e8038 := ⟨t393, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t394 : Tree 13 :=
  (z96 z74 (z81 z74 (z82 (z59 (z50 z67 (z44 z67 (z49 (z18 z147 (z7 z150 (z6 z63 z129))) (z34 (z24 z73 (z25 z73 (z33 z13 (z19 (z22 z37 (z12 z433 (z29 (z32
  z56 (z16 z434 (z43 (z72 z125 (z58 (.S 4 6 0xc98762) (z108 z323 z168))) z105))) z88))) (z38 (z22 z37 (z12 z14 (z29 (z32 z56 (z16 z78 (z43 z142 z105)))
  z88))) z100))))) (z57 (z33 z13 (z19 z13 (z38 (z22 z37 (z12 z37 (z29 z160 z88))) z100))) z107))))) (z101 (z50 z67 (z44 z67 (z49 (z34 z30 (z26 z239 (z9 z308
  (z6 z63 (.G 5 0x87541))))) (z34 (z24 z73 (z25 z73 (z33 z13 (z19 (z17 z92 (z15 z92 (z22 z37 (z12 (z32 z56 (z16 z555 (z43 (z72 z125 (z58 (.S 4 6 0xca9862)
  (z108 z493 z168))) z105))) (z29 (z32 z56 (z16 z76 (z43 z319 z105))) z88))))) (z38 (z22 z37 (z12 z14 (z29 z263 z88))) z100))))) (z57 (z33 z13 (z19 z13 (z38
  z171 z100))) z107))))) (z50 z67 (z44 z67 (z49 (z34 z30 (z57 z30 (z28 z333 (z26 z239 (z18 z147 (z9 z308 (z7 z150 (.H 2713137291760)))))))) (z34 (z24 z73
  (z25 z73 (z33 z13 (z19 (z7 (.T 4 6 8) (z1 (.T 4 6 9) (z2 z60 z286))) (z38 (z22 z37 (z12 z14 (z29 (z32 z56 (z16 z78 (z43 z142 z105))) z88))) z100))))) (z57
  (z33 z13 (z19 z13 (z38 (z22 z37 (z12 z37 (z29 z160 z88))) z100))) z107))))))) (z59 (z50 z67 (z44 z67 (z49 z30 (z34 (z24 z73 (z25 z73 (z33 z40 (z19 (z22
  z51 (z12 z433 (z29 (z32 z65 (z16 z434 (z43 (z72 z144 (z58 (.S 4 6 0xc98762) (z108 z323 z168))) z105))) z88))) (z38 (z22 z51 (z12 z14 (z29 (z32 z65 (z16
  z78 (z43 z142 z105))) z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 (z22 z51 (z12 z37 (z29 z160 z88))) z100))) z107))))) (z101 (z49 z30 (z34 z30 (z57 (z33
  z40 (z19 z40 (z38 z171 z100))) z107))) z149)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case394 : Valid 0x6001804403100c4012006 0x1c02602b00a81280e8078 := ⟨t394, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t395 : Tree 13 :=
  (.B 0 6 (z96 z74 (z81 z74 (z82 (z59 z74 (z28 z333 (z26 z239 (z18 z147 (.G 5 0x76541))))) (z59 (z50 z67 (z44 z67 (z49 z30 (z34 (z24 z73 (z25 z73 (z33 z40
  (z19 (z17 z92 (z15 z92 (z22 z51 (z12 (z32 z65 (z16 z306 (z43 (z72 z144 (z58 z307 (z108 (.S 0 5 0xcb621) z168))) z105))) (z29 (z32 z65 (z16 z76 (z43 z431
  z105))) z88))))) (z38 (z22 z51 (z12 z14 (z29 z432 z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 z494 z100))) z107))))) (z101 (z49 z30 (z34 z30 (z57 z363
  z107))) z149))))) (z96 z74 (z81 z74 (z82 (z59 z74 (z101 z74 (z28 z333 (z26 z239 (z18 z147 z106))))) (z59 (z101 (z50 z67 (z44 z67 (z49 z30 (z34 (z24 z73
  (z25 z73 (z33 z40 (z19 (z17 z92 (z15 z92 (z22 z51 (z12 (z32 z65 (z16 z306 (z43 (z72 z144 (z58 z307 (z108 z493 z168))) z105))) (z29 (z32 z65 (z16 z76 (z43
  z319 z105))) z88))))) (z38 (z22 z51 (z12 z14 (z29 z263 z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 z171 z100))) z107))))) (z50 z67 (z44 z67 (z49 z30 (z34
  (z57 z30 (z24 z73 (z25 z73 (z33 z40 (z19 (z38 z40 (z6 z104 (z5 z156 z224))) (z38 (z22 z51 (z12 z14 (z29 (z32 z65 (z16 z78 (z43 z142 z105))) z88)))
  z100)))))) (z57 (z33 z40 (z19 z13 (z38 (z22 z51 (z12 z37 (z29 z160 z88))) z100))) z107)))))) (z101 (z49 z30 (z34 z30 (z57 (z33 z40 (z19 z40 (z38 z171
  z100))) z107))) z149))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case395 : Valid 0x2001800403100c4012006 0x5802606b00a81280e8038 := ⟨t395, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t396 : Tree 13 :=
  (z123 (z96 z74 (z81 z74 (z82 z74 (z59 (z50 z67 (z44 z67 (z49 z67 (z34 (z24 z73 (z25 z73 (z33 z73 (z19 (z22 z92 (z12 z433 (z29 (z32 z130 (z16 z434 (z43
  (z72 z181 (z58 (.S 4 6 0xc98762) (z108 z323 z168))) z105))) z88))) (z38 (z22 z92 (z12 z14 (z29 (z32 z130 (z16 z78 (z43 z142 z105))) z88))) z100))))) (z57
  (z33 z73 (z19 z13 (z38 (z22 z92 (z12 z37 (z29 z160 z88))) z100))) z107))))) (z101 (z49 z67 (z34 z30 (z57 (z33 z73 (z19 z40 (z38 z171 z100))) z107)))
  z149))))) (.B 0 6 (z82 z74 (z59 z74 (z101 (z49 z67 (z34 z67 (z57 z363 z107))) z149))) z219))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case396 : Valid 0x1800401100c4012006 0x3802602b02a81280e8038 := ⟨t396, by decide +kernel⟩

def t397 : Tree 13 :=
  (.B 4 5 z402 (.B 0 5 z278 z336))
theorem case397 : Valid 0x800400100c4012006 0x1400b01a8028068018 := ⟨t397, by decide +kernel⟩

def t398 : Tree 13 :=
  z301
theorem case398 : Valid 0x40040010044052006 0x800b00a80a8028018 := ⟨t398, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t399 : Tree 13 :=
  (.B 2 6 z47 (.B 1 6 z172 (z140 (z123 (z96 z170 (z81 z332 (z82 (z28 z333 (z26 z239 (z18 z147 z556))) (z59 z301 (z101 (z49 z30 (z34 z246 (z57 (z33 z40 (z19
  z412 (z38 z171 z100))) z107))) z149))))) (.B 0 6 (z96 z170 (z81 z332 (z82 (z28 z333 (z26 z239 (z18 z147 z556))) (z59 (z50 z227 (z44 z490 (z49 z30 (z34
  (z24 z292 (z25 z552 (z33 z40 (z19 (z22 z51 (z12 (.S 4 6 0xa98752) (z29 (z32 z65 (z16 (.S 4 6 0xb98752) (z43 z431 z105))) z88))) (z38 (z22 z51 (z12 z14
  (z29 z432 z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 z494 z100))) z107))))) (z101 (z49 z30 (z34 z30 (z57 z363 z107))) z149))))) (z96 z170 (z81 z332 (z82
  (z28 z333 (z26 z239 (z18 z147 z556))) (z59 (z49 z30 (z34 z676 (z57 (z33 z40 (z19 z611 (z38 (z22 z51 (z12 z543 (z29 z160 z88))) z100))) z107))) (z101 (z49
  z30 (z34 z30 (z57 (z33 z40 (z19 z40 (z38 z171 z100))) z107))) z149))))))) (z123 z301 (.B 0 6 (z82 z74 (z59 z128 (z101 (z49 z67 (z34 z236 (z57 z363 z107)))
  z149))) z219)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case399 : Valid 0x300240110044012006 0xc00b00a80a8068018 := ⟨t399, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t400 : Tree 13 :=
  (.B 0 5 (.B 2 6 z47 (.B 1 6 z172 (z140 (z96 z170 (z81 z332 (z82 (z28 z333 (z26 z239 (z18 z147 z556))) (z59 (z50 z227 (z44 z490 (z49 z30 (z34 (z24 z292
  (z25 z552 (z33 z40 (z19 (z17 z379 (z15 z711 (z22 z51 (z12 (z32 z65 (z16 z306 (z43 (z72 z144 (z58 z307 (z108 (.S 0 5 0xcb521) z168))) z105))) (z29 (z32 z65
  (z16 z76 (z43 (.S 0 5 0xba521) z105))) z88))))) (z38 (z22 z51 (z12 z14 (z29 (.S 0 5 0xa9521) z88))) z100))))) (z57 (z33 z40 (z19 z13 (z38 (.S 0 5 0x98521)
  z100))) z107))))) (z101 (z49 z30 (z34 z30 (z57 (.S 0 5 0x87521) z107))) z149))))) (z123 (z96 z170 (z81 z332 (z82 z74 (z59 (z50 z227 (z44 z490 (z49 z67
  (z34 (z24 z292 (z25 z552 (z33 z73 (z19 (z22 z92 (z12 z433 (z29 (z32 z130 (z16 z434 (z43 (.S 0 5 0xba521) z105))) z88))) (z38 (z22 z92 (z12 z14 (z29 (.S 0
  5 0xa9521) z88))) z100))))) (z57 (z33 z73 (z19 z13 (z38 (.S 0 5 0x98521) z100))) z107))))) (z101 (z49 z67 (z34 z30 (z57 (.S 0 5 0x87521) z107))) z149)))))
  (.B 0 6 (z82 z74 (z59 z74 (z101 (.S 0 5 0x76521) z149))) z219))))) (.B 2 6 z47 (.B 1 6 z172 (z140 (z123 z172 (.B 0 6 z47 (z96 z170 (z81 z332 (z82 (z59
  z332 (z101 z170 (z28 z333 (z26 z239 (.H 2503725708208))))) (z59 (z50 z227 (z44 z490 (z49 z30 (z34 (z33 z40 (z19 z716 (z38 (z22 z51 (z12 (.P
  0xcb965a8734120 0xcb7a659834120) (z29 (z32 z65 (z16 (.P 0xca965b8734120 0xc7ba659834120) (z43 z142 z105))) z88))) z100))) (z57 (z33 z40 (z19 z13 (z38 (z22
  z51 (z12 z37 (z29 z160 z88))) z100))) z107))))) (z101 (z49 z30 (z34 z30 (z57 (z33 z40 (z19 z40 (z38 z171 z100))) z107))) z149))))))) (z123 (z82 z74 (z59
  z621 (z101 (z49 z67 (z34 z365 (z57 (z33 z73 (z19 z270 (z38 z171 z100))) z107))) z149))) (.B 0 6 (z82 z74 (z59 z74 (z101 (z49 z67 (z34 z67 (z57 z363
  z107))) z149))) z219))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case400 : Valid 0x100040110044012006 0x2c02b00a80a8068018 := ⟨t400, by decide +kernel⟩

def t401 : Tree 13 :=
  (.B 4 5 z301 (.B 0 5 (z140 z47 (z123 z172 (.B 0 6 (z82 z170 (z59 z332 (z101 (.S 0 5 0x76521) z149))) z219))) z336))
theorem case401 : Valid 0x40010044012006 0x1c00b01a80a8068018 := ⟨t401, by decide +kernel⟩

def t402 : Tree 13 :=
  z395
theorem case402 : Valid 0x80090004012006 0x70028068028018 := ⟨t402, by decide +kernel⟩

def t403 : Tree 13 :=
  (.T 1 3 5)
theorem case403 : Valid 0x1c0000110084052006 0xf00a8068028018 := ⟨t403, by decide +kernel⟩

def t404 : Tree 13 :=
  z310
theorem case404 : Valid 0x2e0200010084052026 0x1000f01a8068028018 := ⟨t404, by decide +kernel⟩

def t405 : Tree 13 :=
  z294
theorem case405 : Valid 0x3802c02002101840d2006 0x1200f01a8068028038 := ⟨t405, by decide +kernel⟩

def t406 : Tree 13 :=
  z295
theorem case406 : Valid 0x5c02c06000101840d2046 0x2001200f03a8068028038 := ⟨t406, by decide +kernel⟩

def t407 : Tree 13 :=
  z447
theorem case407 : Valid 0x3005802c06000103841d2006 0x2401200f03a8068028078 := ⟨t407, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t408 : Tree 13 :=
  (z59 (z50 (z24 z164 (z25 z175 (z19 (z17 z132 (z15 z153 (z12 (z21 z117 (z20 z152 (z16 (z71 z185 (z62 z245 (z58 (.S 4 7 0xcba9765) z131))) z42))) z41)))
  z52))) (z44 z279 (z34 (z24 z13 (z25 z175 (z19 (z17 z37 (z15 z153 (z12 (z21 z56 (z20 z152 (z16 z68 z42))) z41))) z52))) z84))) (z101 z183 (z50 (z44 z279
  (z49 (z34 z30 (z57 z169 (z24 z164 (z25 z175 (z33 (z19 (z38 (z17 z132 (z15 z153 (z22 (z12 (z29 (z21 z117 (z20 z152 (z32 (.S 3 6 0xba9871) (z16 (z43 z142
  (z28 z133 (z31 z273 (z27 z495 z69)))) z42)))) (z28 z133 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z3 z226 (z0 z496 (z8 z497 (z10 (.T 3 8 10)
  z557))))))))))) z41) (z12 (z29 (z21 z117 (z20 z152 (z32 (.P 0xcab9786543210 0xcab9786543210) (z16 (z43 z142 (z28 z133 (z31 z273 (z27 z495 z69)))) z42))))
  (z28 z133 (z3 z226 (z0 z496 z23)))) z41)))) (z28 z133 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z4 z290 (z1 (.T 4 6 9) (z5 z369 (z2 z303
  z429))))))))))) z52) (z19 (z38 (z17 z132 (z15 z153 (z22 z14 (z12 (z29 (z21 z117 (z20 z152 (z32 z78 (z16 (z43 z142 (z28 z133 (z31 z273 (z27 z495 z69))))
  z42)))) (z28 z133 (z3 z226 (z0 z496 z23)))) z41)))) (z28 z133 (z4 z290 (z1 (.T 4 6 9) z35)))) z52)))))) (z34 (z24 z164 (z25 z175 (z19 (z17 z132 (z15 z153
  (z12 (z21 z117 (z20 z152 (z16 (z71 z185 (z62 z245 (z58 z274 z131))) z42))) z41))) z52))) (z57 z169 z107)))) (z44 z279 (z34 (z24 z13 (z25 z175 (z19 (z17
  z37 (z15 z153 (z12 (z21 z56 (z20 z152 (z16 (z71 z125 (z62 z245 (z58 z274 z131))) z42))) z41))) z52))) z84)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case408 : Valid 0x6005802c06004103840d2006 0x1002401200f03a8068128078 := ⟨t408, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

def t409 : Tree 13 :=
  (z59 (z50 (z49 z30 (z34 (z24 z164 (z25 z175 (z19 (z17 z132 (z15 z153 (z12 (z21 z117 (z20 z152 (z16 z68 z42))) z41))) z52))) (z57 z169 z107))) (z44 z279
  (z34 (z24 z13 (z25 z175 (z19 (z17 z37 (z15 z153 (z12 (z21 z56 (z20 z152 (z16 z68 z42))) z41))) z52))) z84))) (z101 z183 z149))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case409 : Valid 0x2005802c06000103840d2006 0x5002401200f07a8068128078 := ⟨t409, by decide +kernel⟩

def t410 : Tree 13 :=
  (z81 z447 (z59 (z50 z30 (z44 z279 (z34 (z24 z40 (z25 z175 (z19 (z17 z51 (z15 z153 (z12 (z21 z65 (z20 z152 (z16 z68 z42))) z41))) z52))) z84))) z134))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case410 : Valid 0x5802c06000101840d2006 0x2002401200f03a8268028078 := ⟨t410, by decide +kernel⟩

def t411 : Tree 13 :=
  (.B 0 6 z295 z219)
theorem case411 : Valid 0x1802c02000101840d2006 0x6001204f03a8068028038 := ⟨t411, by decide +kernel⟩

def t412 : Tree 13 :=
  z189
theorem case412 : Valid 0x7402c0600210184052046 0x801200f01a80680a8038 := ⟨t412, by decide +kernel⟩

def t413 : Tree 13 :=
  z74
theorem case413 : Valid 0x3007002c0600210384152006 0xc01200f01a80680a8078 := ⟨t413, by decide +kernel⟩

def t414 : Tree 13 :=
  z183
theorem case414 : Valid 0x6807002c0600610384052086 0x1000c01200f01a80681a8078 := ⟨t414, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t415 : Tree 13 :=
  (z44 z67 (z49 (z57 z169 (z24 z164 (z25 (z33 z184 (z19 (z38 z240 (z17 z132 (z15 z498 (z22 (z12 (z29 (z21 z117 (z20 z435 (z32 (.S 3 6 0xba8761) (z16 (z43
  (z71 z185 (z62 (.S 1 5 0xc9530) (z72 (.S 3 6 0xca8761) (z58 (z108 z323 (z4 (.T 1 5 9) (.B 5 12 (.T 4 5 12) (.B 9 12 (.T 4 9 12) (.G 5 0xc9530)))))
  z131)))) (z4 (.T 1 5 9) (z31 z273 (z97 z291 (.G 5 0xb9530))))) z42)))) (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z3 z226 (z0 z368 (z8 z497
  (z10 (.T 3 8 10) z557))))))))))) z41) (z12 (z29 (z21 z117 (z20 z435 (z32 z76 (z16 (z43 (z11 z110 (z97 z291 (z137 z231 z558))) (z4 (.T 1 5 9) (z31 z273
  (z97 z291 (.G 5 0xb9530))))) z42)))) (z4 (.T 1 5 9) (z3 z226 (z11 z110 z109)))) z41))))) z165)) (z33 (z19 (z38 (z17 z132 (z15 z14 (z22 (.S 3 6 0xa98761)
  (z12 (z29 (.P 0xcb5a876942301 0xcb95876a42301) (z21 z117 (z20 z78 (z32 (.S 3 6 0xb98761) (z16 (z43 (.P 0xca5b876942301 0xc9b5876a42301) (z3 z226 (z31 z273
  (z137 (.T 4 10 11) (.G 5 0xba530))))) z42))))) z41)))) (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z4 z290 (z1 z272 (z5 z369 (z2 z303
  z429))))))))))) z52) (z19 (z17 z132 (z15 z14 (z22 z14 (z12 (z21 z117 (z20 z78 (z32 z78 (z16 (z1 (.T 4 6 9) (z0 z496 (z11 z110 (z27 z495 (z97 z291 (.H
  3342591248946)))))) z42)))) z41)))) z52))))) (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 z498 (z12 (z21 z117 (z20 z435 (z16 (z71 z185 (z62 (.S 1 5
  0xc9530) (z58 z274 z131))) z42))) z41))) z165)) (z19 (z17 z132 (z15 z14 (z12 (z21 z117 (z20 z78 (z16 (z71 z185 (z62 z202 (z58 z274 z131))) z42))) z41)))
  z52))) (z57 z169 z107))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case415 : Valid 0x4006007002c0600610784052006 0x1800c01200f01a80681a80f8 := ⟨t415, by decide +kernel⟩

def t416 : Tree 13 :=
  (z44 (z49 z186 (z34 (z24 z13 (z25 z499 (z19 (z17 z37 (z15 z398 (z12 (z21 z56 (z20 z436 (z16 (z71 z125 (z62 (.S 1 5 0xc8530) (z58 z274 z131))) z42)))
  z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 (z71 z125 (z62 z125 (z58 z274 z131))) z42))) z41))) z52)))
  z84))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case416 : Valid 0x6007002c0600610384052006 0x4001800c01200f01a84681a80f8 := ⟨t416, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t417 : Tree 13 :=
  (z59 (z50 (z49 z30 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 z498 (z12 (z21 z117 (z20 z435 (z16 z68 z42))) z41))) z165)) (z19 (z17 z132 (z15 z14
  (z12 (z21 z117 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z169 z107))) (z44 (z49 z186 (z34 (z24 z13 (z25 z499 (z19 (z17 z37 (z15 z398 (z12 (z21 z56 (z20
  z436 (z16 z68 z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (z101
  z183 z149))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case417 : Valid 0x2007002c0600210384052006 0x5000c01200f05a80681a8078 := ⟨t417, by decide +kernel⟩

def t418 : Tree 13 :=
  (z81 (z82 z206 (z59 (z50 z30 (z44 z378 (z34 (z24 z40 (z25 z213 (z19 (z17 z51 (z15 z145 (z12 (z21 z65 (z20 z148 (z16 z68 z42))) z41))) z52))) z84))) z212))
  (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case418 : Valid 0x7002c0600210184052006 0x2000c01200f01a82680a8078 := ⟨t418, by decide +kernel⟩

def t419 : Tree 13 :=
  z189
theorem case419 : Valid 0x3402c0200210184052046 0x4801204f01a80680a8038 := ⟨t419, by decide +kernel⟩

def t420 : Tree 13 :=
  z74
theorem case420 : Valid 0x3003002c0200210384152006 0x4c01204f01a80680a8078 := ⟨t420, by decide +kernel⟩

def t421 : Tree 13 :=
  z74
theorem case421 : Valid 0xe003002c0a00610384052006 0x1004c01204f01a80681a8078 := ⟨t421, by decide +kernel⟩

def t422 : Tree 13 :=
  z183
theorem case422 : Valid 0x6803002c0200610384052086 0x9004c0120cf01a80681a8078 := ⟨t422, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t423 : Tree 13 :=
  (z44 z67 (z49 (z34 z67 (z57 z169 (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (.H 2716796326898)))))))) (z34 (z57 z169 (z24 z164 (z25 (z33 z184 (z19
  (z38 z240 (z9 z201 (z4 (.T 1 5 9) (z2 z60 z91)))) z165)) (z33 (z19 (z38 (z17 z132 (z15 z14 (z22 (z12 (z29 (.P 0xcb8765a942301 0xcb65a98742301) (z28 z48
  (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z3 z226 (z0 z368 (z8 z497 (z10 z173 z557))))))))))) z41) (z12 (z29 (z21 z117 (z20 z78 (z32 (.P
  0xcab9867543210 0xcab9867543210) (z16 (z43 z142 (z9 z201 (z31 z273 (z87 z370 z474)))) z42)))) (z9 z201 (z3 z226 (z10 z173 z176)))) z41)))) (z28 z48 (z26
  z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z4 z290 (z1 z272 (z5 z369 (z2 z60 z429))))))))))) z52) (z19 (z38 (z17 z132 (z15 z14 (z22 z14 (z12 (z29 (z21
  z117 (z20 z78 (z32 z78 (z16 (z43 z142 (z9 z201 (z31 z273 (z87 z370 z474)))) z42)))) (z9 z201 (z3 z226 (z10 z173 z176)))) z41)))) (z9 z201 (z4 z290 (z2 z60
  z91)))) z52))))) (z57 z169 z107))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case423 : Valid 0x4006003002c0200610784052006 0x9804c0120cf01a80681a80f8 := ⟨t423, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t424 : Tree 13 :=
  (z44 (z49 z186 (z34 (z57 z258 (z24 z13 (z25 z499 (z33 (z19 (z38 (z17 z37 (z15 z398 (z22 (.P 0xcb85a76942301 0xcb85a76942301) (z12 (z29 (z21 z56 (z20 z436
  (z32 (.P 0xca85b76942301 0xc8b5a76942301) (z16 (z43 z142 (z9 (.T 1 5 8) (z31 z273 (z87 z370 z474)))) z42)))) (z9 (.T 1 5 8) (z3 z226 (z10 z173 z176))))
  z41)))) (z17 z37 (z15 z398 (z22 (z12 (z29 (.P 0xcb85976a42301 0xcb58a76942301) (z28 z48 (z26 z204 (z18 z203 (z4 z290 (z1 z272 (z5 z369 (z3 z226 (z0 z368
  (z8 z497 (z11 (.T 3 9 10) (.G 6 0xa97650)))))))))))) z41) (z12 (z21 z56 (z20 z436 (z32 z76 (z16 (z9 (.T 1 5 8) (z4 z290 (z2 z60 (z3 z226 (z10 z173 (z11
  z110 (z31 z273 (z87 z370 (z97 z291 (.H 3342598048730)))))))))) z42)))) z41))))) z52) (z19 (z38 (z17 z37 (z15 z398 (z22 z14 (z12 (z29 (z2 z60 (z10 z173
  (z11 z95 z559))) (z9 (.T 1 5 8) (z3 z226 (z10 z173 z176)))) z41)))) (z9 (.T 1 5 8) (z4 z290 (z2 z60 z91)))) z52))))) z174)) (z34 (z24 z13 (z25 z13 (z19
  (z17 z37 (z15 z37 (z12 (z2 z60 (z10 z173 (z11 z110 z135))) z41))) z52))) z84))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case424 : Valid 0x6003002c0200610384052006 0x4009804c0120cf01a84681a80f8 := ⟨t424, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t425 : Tree 13 :=
  (z59 (z50 (z49 z30 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 z498 (z12 (z21 z117 (z20 z435 (z16 (z71 z185 (z62 (.S 1 5 0xc9530) (z58 z241 z131)))
  z42))) z41))) z165)) (z19 (z17 z132 (z15 z14 (z12 (z21 z117 (z20 z78 (z16 (z71 z185 (z62 z202 (z58 z241 z131))) z42))) z41))) z52))) (z57 z169 z107)))
  (z44 (z49 z186 (z34 (z24 z13 (z25 z499 (z19 (z17 z37 (z15 z398 (z12 (z21 z56 (z20 z436 (z16 (z71 z125 (z62 (.S 1 5 0xc8530) (z58 z241 z131))) z42)))
  z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 (z71 z125 (z62 z125 (z58 z241 z131))) z42))) z41))) z52)))
  z84))) (z101 z183 z149))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case425 : Valid 0x2003002c0200210384052006 0x5004c01204f05a80681a8078 := ⟨t425, by decide +kernel⟩

def t426 : Tree 13 :=
  (z81 (z82 z206 (z59 (z50 z30 (z44 z378 (z34 (z24 z40 (z25 z213 (z19 (z17 z51 (z15 z145 (z12 (z21 z65 (z20 z148 (z16 (z71 z144 (z62 z232 (z58 z241 z131)))
  z42))) z41))) z52))) z84))) z212)) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 (z71 z144 (z62 z144
  (z58 z241 z131))) z42))) z41))) z52))) z84))) z134))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case426 : Valid 0x3002c0200210184052006 0x2004c01204f01a82680a8078 := ⟨t426, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t427 : Tree 13 :=
  (z123 (z96 (z82 z74 (z59 (z50 (z49 z67 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 z498 (z12 (z21 z117 (z20 z435 (z16 z68 z42))) z41))) z165)) (z19
  (z17 z132 (z15 z14 (z12 (z21 z117 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z169 z107))) (z44 (z49 z186 (z34 (z24 z13 (z25 z499 (z19 (z17 z37 (z15 z398
  (z12 (z21 z56 (z20 z436 (z16 z68 z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 z68 z42))) z41)))
  z52))) z84))) (z101 z183 z149))) (z81 (z82 z206 (z59 (z50 z30 (z44 z378 (z34 (z24 z40 (z25 z213 (z19 (z17 z51 (z15 z145 (z12 (z21 z65 (z20 z148 (z16 z68
  z42))) z41))) z52))) z84))) z212)) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41)))
  z52))) z84))) z134))) (.B 0 6 z189 z219))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case427 : Valid 0x1002c0200010184052006 0x2801200f03a80680a8038 := ⟨t427, by decide +kernel⟩

def t428 : Tree 13 :=
  (.B 1 6 (z140 z294 (z123 (z96 z74 (z81 z447 (z59 (z50 z67 (z44 z279 (z34 (z24 z73 (z25 z175 (z19 (z17 z92 (z15 z153 (z12 (z21 z130 (z20 z152 (z16 z68
  z42))) z41))) z52))) z84))) z134))) z309)) (z123 (z96 z74 (z81 z74 (z59 (z50 z67 (z44 z67 (z34 (z24 z73 (z25 z73 (z19 (z17 z92 (z15 z92 (z12 (z21 z130
  (z20 z130 (z16 z68 z42))) z41))) z52))) z84))) z134))) z228))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case428 : Valid 0x2c0200010084052006 0x1001200f01a8168028038 := ⟨t428, by decide +kernel⟩

def t429 : Tree 13 :=
  (.B 0 5 z310 z336)
theorem case429 : Valid 0xc0000010084052006 0x3002f01a8068028018 := ⟨t429, by decide +kernel⟩

def t430 : Tree 13 :=
  z278
theorem case430 : Valid 0x3a0200110084012026 0x400f00a8068068018 := ⟨t430, by decide +kernel⟩

def t431 : Tree 13 :=
  z47
theorem case431 : Valid 0x180380200110184092006 0x600f00a8068068038 := ⟨t431, by decide +kernel⟩

def t432 : Tree 13 :=
  z189
theorem case432 : Valid 0x740380600310184012046 0x800600f00a80680e8038 := ⟨t432, by decide +kernel⟩

def t433 : Tree 13 :=
  z170
theorem case433 : Valid 0x300700380600310384112006 0xc00600f00a80680e8078 := ⟨t433, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t434 : Tree 13 :=
  (z101 z183 (z50 (z44 z227 (z49 (z57 z169 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 (z22 z371 (z12 (z21 z117 (z20 z399 (z32 z397 (z16 (z11 (.T 1 9 10)
  (z97 z291 (z137 (.T 4 10 11) z558))) z42)))) z372)) (z22 z430 (z12 (z21 z117 (z20 z76 (z32 z397 (z16 (z11 z110 (z97 z291 (z137 (.T 4 10 11) z558)))
  z42)))) z41)))) z165)) (z33 z554 (z19 (z38 z395 (z17 z132 (z15 z14 (z22 z430 (z12 (z29 (.P 0xcb9a876542301 0xcb9a876542301) (z21 z117 (z20 z78 (z32 z397
  (z16 (z43 (.P 0xca9b876542301 0xc9ba876542301) (z28 z48 (z4 z290 (z1 (.T 4 6 9) (z3 z226 (z0 z496 (z11 z110 (z31 z273 (z27 z495 (z97 z291 (.H
  3340150362155))))))))))) z42))))) z41))))) z52))))) (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 (z22 z371 (z12 (z21 z117 (z20 z399 (z16 (z71 z185
  (z62 (.S 1 5 0xca930) (z58 z274 z131))) z42))) z372)) (z12 (z21 z117 (z20 z76 (z16 (z71 z185 (z62 z351 (z58 z274 z131))) z42))) z41))) z165)) (z19 (z17
  z132 (z15 z14 (z12 (z21 z117 (z20 z78 (z16 (z71 z185 (z62 z202 (z58 z274 z131))) z42))) z41))) z52))) (z57 z169 z107)))) (z44 (z49 z186 (z34 (z24 z13 (z25
  (z33 z184 (z19 (z17 z37 (z15 z400 (z12 (z21 z56 (z20 z437 (z16 (z71 z125 (z62 (.S 1 5 0xc9830) (z58 z274 z131))) z42))) z41))) z165)) (z19 (z17 z37 (z15
  z14 (z12 (z21 z56 (z20 z78 (z16 (z71 z125 (z62 z202 (z58 z274 z131))) z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21
  z56 (z20 z56 (z16 (z71 z125 (z62 z125 (z58 z274 z131))) z42))) z41))) z52))) z84))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case434 : Valid 0x600700380600710384012006 0x1000c00600f00a80681e8078 := ⟨t434, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t435 : Tree 13 :=
  (z59 (z50 (z49 z30 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 (z22 z371 (z12 (z21 z117 (z20 z399 (z16 z68 z42))) z372)) (z12 (z21 z117 (z20 z76
  (z16 z68 z42))) z41))) z165)) (z19 (z17 z132 (z15 z14 (z12 (z21 z117 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z169 z107))) (z44 (z49 z186 (z34 (z24 z13
  (z25 (z33 z184 (z19 (z17 z37 (z15 z400 (z12 (z21 z56 (z20 z437 (z16 z68 z42))) z41))) z165)) (z19 (z17 z37 (z15 z14 (z12 (z21 z56 (z20 z78 (z16 z68 z42)))
  z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (z101 z183 z149))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case435 : Valid 0x200700380600310384012006 0x5000c00600f04a80681e8078 := ⟨t435, by decide +kernel⟩

def t436 : Tree 13 :=
  (z81 (z82 z206 (z59 (z50 z30 (z44 (z49 z186 (z34 (z24 z40 (z25 z311 (z19 (z17 z51 (z15 z293 (z12 (z21 z65 (z20 z312 (z16 z68 z42))) z41))) z52))) z174))
  (z34 (z24 z40 (z25 z13 (z19 (z17 z51 (z15 z37 (z12 (z21 z65 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) z212)) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25
  z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case436 : Valid 0x700380600310184012006 0x2000c00600f00a82680e8078 := ⟨t436, by decide +kernel⟩

def t437 : Tree 13 :=
  z189
theorem case437 : Valid 0x340380200310184012046 0x4800604f00a80680e8038 := ⟨t437, by decide +kernel⟩

def t438 : Tree 13 :=
  z170
theorem case438 : Valid 0x300300380200310384112006 0x4c00604f00a80680e8078 := ⟨t438, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t439 : Tree 13 :=
  (z59 z74 (z101 z183 (z50 (z44 z227 (z49 (z34 z67 (z57 z169 (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (.H 2716796326898)))))))) (z34 (z57 z169 (z24
  z164 (z25 (z33 z184 (z19 (z38 z240 (z17 z132 (z15 (z22 z371 (z12 (z29 z401 (z2 z60 (z10 z173 (z11 (.T 1 9 10) (.G 5 0xa9830))))) z372)) (z22 (z12 (z29
  z615 (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z3 z491 (z0 z368 (z8 z497 (z10 z173 z557))))))))))) z41) (z12 (z29 (z21 z117 (z20 z76 (z32
  z76 (z16 (z43 (z11 z110 (z97 z291 (z137 z231 z558))) (z2 z60 (z87 z370 (z97 z291 (.G 5 0xb9830))))) z42)))) (z2 z60 (z10 z173 (z11 z110 (.G 5 0xa9830)))))
  z41))))) z165)) (z33 (z19 (z38 z544 (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z4 z271 (z1 z272 (z5 z369 (z2 z60 z429))))))))))) z52) (z19
  (z17 z132 (z15 z14 (z22 z14 (z12 (z21 z117 (z20 z78 (z32 z78 (z16 (z9 z201 (z4 z290 (z2 z60 (z3 z226 (z10 z173 (z11 z110 (z31 z273 (z87 z370 (z97 z291 (.H
  3341370813817)))))))))) z42)))) z41)))) z52))))) (z57 z169 z107)))) (z44 (z49 z186 (z34 (z24 z13 (z25 (z33 z184 (z19 (z17 z37 (z15 z400 (z22 z630 (z12 (z2
  (.T 1 8 9) (z10 z173 (z11 z110 z559))) z41)))) z165)) (z33 z717 (z19 (z17 z37 (z15 z14 (z22 z630 (z12 (z2 z60 (z10 z173 (z11 z110 z559))) z41)))) z52))))
  z174)) (z49 z395 (z34 (z24 z13 (z25 z13 (z33 z717 (z19 (z17 z37 (z15 z37 (z22 z630 (z12 (z9 (.T 4 5 8) (z4 z290 (z2 z60 (z3 z226 (z10 z173 (.H
  3133177985454)))))) z41)))) z52)))) z84))))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case439 : Valid 0x600300380200710384012006 0x1004c00604f00a80681e8078 := ⟨t439, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t440 : Tree 13 :=
  (z59 (z50 (z49 z30 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 (z22 z371 (z12 (z21 z117 (z20 z399 (z16 (z71 z185 (z62 (.S 1 5 0xca930) (z58 z241
  z131))) z42))) z372)) (z12 (z21 z117 (z20 z76 (z16 (z71 z185 (z62 z351 (z58 z241 z131))) z42))) z41))) z165)) (z19 (z17 z132 (z15 z14 (z12 (z21 z117 (z20
  z78 (z16 (z71 z185 (z62 z202 (z58 z241 z131))) z42))) z41))) z52))) (z57 z169 z107))) (z44 (z49 z186 (z34 (z24 z13 (z25 (z33 z184 (z19 (z17 z37 (z15 z400
  (z12 (z21 z56 (z20 z437 (z16 (z71 z125 (z62 (.S 1 5 0xc9830) (z58 z241 z131))) z42))) z41))) z165)) (z19 (z17 z37 (z15 z14 (z12 (z21 z56 (z20 z78 (z16
  (z71 z125 (z62 z202 (z58 z241 z131))) z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 (z71 z125 (z62
  z125 (z58 z241 z131))) z42))) z41))) z52))) z84))) (z101 z183 z149))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case440 : Valid 0x200300380200310384012006 0x5004c00604f04a80681e8078 := ⟨t440, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t441 : Tree 13 :=
  (z81 (z82 z206 (z59 (z50 z30 (z44 (z49 z186 (z34 (z24 z40 (z25 z311 (z19 (z17 z51 (z15 z293 (z12 (z21 z65 (z20 z312 (z16 (z71 z144 (z62 z483 (z58 z241
  z131))) z42))) z41))) z52))) z174)) (z34 (z24 z40 (z25 z13 (z19 (z17 z51 (z15 z37 (z12 (z21 z65 (z20 z56 (z16 (z71 z144 (z62 z125 (z58 z241 z131))) z42)))
  z41))) z52))) z84))) z212)) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 (z71 z144 (z62 z144 (z58 z241
  z131))) z42))) z41))) z52))) z84))) z134))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case441 : Valid 0x300380200310184012006 0x2004c00604f00a82680e8078 := ⟨t441, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t442 : Tree 13 :=
  (z123 (z96 (z82 (.P 0xcba9867542301 0xcba9867542301) (z59 (z50 (z49 (.P 0xcba9768542301 0xcba9687542301) (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15
  (z22 z371 (z12 (z21 z117 (z20 z399 (z16 z68 z42))) z372)) (z12 (z21 z117 (z20 z76 (z16 z68 z42))) z41))) z165)) (z19 (z17 z132 (z15 z14 (z12 (z21 z117
  (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z169 z107))) (z44 (z49 z186 (z34 (z24 z13 (z25 (z33 z184 (z19 (z17 z37 (z15 z400 (z12 (z21 z56 (z20 z437 (z16
  z68 z42))) z41))) z165)) (z19 (z17 z37 (z15 z14 (z12 (z21 z56 (z20 z78 (z16 z68 z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37
  (z12 (z21 z56 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (z101 z183 z149))) (z81 (z82 z206 (z59 (z50 z30 (z44 (z49 z186 (z34 (z24 z40 (z25 z311 (z19
  (z17 z51 (z15 z293 (z12 (z21 z65 (z20 z312 (z16 z68 z42))) z41))) z52))) z174)) (z34 (z24 z40 (z25 z13 (z19 (z17 z51 (z15 z37 (z12 (z21 z65 (z20 z56 (z16
  z68 z42))) z41))) z52))) z84))) z212)) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41)))
  z52))) z84))) z134))) (.B 0 6 z189 z219))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case442 : Valid 0x100380200110184012006 0x2800600f02a80680e8038 := ⟨t442, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t443 : Tree 13 :=
  (.B 1 6 (z140 z294 (z123 (z96 z74 (z81 (z82 z206 (z59 (z50 z67 (z44 (.S 1 5 0x87630) (z34 (z24 z73 (z25 (.S 1 5 0x97630) (z19 (z17 z92 (z15 (.S 1 5
  0xa7630) (z12 (z21 z130 (z20 (.S 1 5 0xb7630) (z16 z68 z42))) z41))) z52))) z84))) z212)) (z59 (z50 z67 (z44 z30 (z34 (z24 z73 (z25 z40 (z19 (z17 z92 (z15
  z51 (z12 (z21 z130 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))) z309)) (z123 (z96 z74 (z81 z74 (z59 (z50 z67 (z44 z67 (z34 (z24 z73 (z25 z73 (z19
  (z17 z92 (z15 z92 (z12 (z21 z130 (z20 z130 (z16 z68 z42))) z41))) z52))) z84))) z134))) z228))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case443 : Valid 0x380200110084012006 0x1000600f00a8168068038 := ⟨t443, by decide +kernel⟩

def t444 : Tree 13 :=
  z278
theorem case444 : Valid 0x1a0000110084012026 0x2402f00a8068068018 := ⟨t444, by decide +kernel⟩

def t445 : Tree 13 :=
  z47
theorem case445 : Valid 0x180180000110184092006 0x2602f00a8068068038 := ⟨t445, by decide +kernel⟩

def t446 : Tree 13 :=
  z47
theorem case446 : Valid 0x700180400310184012006 0x802602f00a80680e8038 := ⟨t446, by decide +kernel⟩

def t447 : Tree 13 :=
  z189
theorem case447 : Valid 0x340180000310184012046 0x4802606f00a80680e8038 := ⟨t447, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t448 : Tree 13 :=
  (z81 z170 (z82 (z59 z170 (z101 z183 (z28 z48 (z26 z204 (z18 z203 z106))))) (z59 (z101 z183 (z50 (z49 z30 (z34 (z57 z169 (z24 z164 (z25 (z33 z184 (z19 (z38
  z240 (z6 z244 (z5 z156 (z2 z60 z354)))) z165)) (z33 (z19 (z38 z544 (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (z6 z244 (z4 z271 (z1 z272 (z5 z156 (z2
  z60 z429))))))))))) z52) (z19 (z38 (z17 z132 (z15 z14 (z22 z14 (z12 (z29 (z21 z117 (z20 z78 (z32 z78 (z16 (z43 z142 (z6 z244 (z53 (.T 4 7 11) (z87 z370
  (.G 5 0xb8730))))) z42)))) (z6 z244 (z8 z396 (z10 z173 z486)))) z41)))) (z6 z244 (z5 z156 (z2 z60 z354)))) z52))))) (z57 z169 z107))) (z44 (z49 z186 (z34
  (z57 z258 (z24 z13 (z25 (z33 z184 (z19 (z38 z240 (z6 z104 (z5 z156 (z2 (.T 1 8 9) z354)))) z165)) (z33 (z19 (z17 z37 (z15 z14 (z22 (.P 0xcb87a96542301
  0xcb87a96542301) (z12 (z29 (z21 z56 (z20 z78 (z32 (.P 0xca87b96542301 0xc8b7a96542301) (z16 (z43 (.P 0xc87ba96542301 0xc987ba6542301) (z6 z104 (z53 (.T 4
  7 11) (z87 z370 (.G 5 0xb8730))))) z42)))) (z6 z104 (z8 z396 (z10 z173 z486)))) z41)))) z52) (z19 (z38 (z17 z37 (z15 z14 (z22 z14 (z12 (z29 (z2 z60 (z10
  z173 (z11 z95 z559))) (z6 z104 (z8 z396 (z10 z173 z486)))) z41)))) (z6 z104 (z5 z156 (z2 z60 z354)))) z52))))) z174)) (z49 (z34 (z24 z13 (z25 z13 (z33
  z718 (z19 (z38 z718 (z17 z37 (z15 z37 (z22 z719 (z12 (z29 z719 (z5 z156 (z8 z396 (z11 z110 z418)))) z41))))) z52)))) z84) (z34 (z24 z13 (z25 z13 (z33 z13
  (z19 (z17 z37 (z15 z37 (z22 z37 (z12 (z6 z104 (z5 z156 (z2 z60 (z8 z396 (z10 z173 (.H 3133177986102)))))) z41)))) z52)))) z84))))) (z101 z183 z149))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case448 : Valid 0x200300180000310384012006 0x4c02606f00a80680e8078 := ⟨t448, by decide +kernel⟩

def t449 : Tree 13 :=
  (z81 (z82 z206 (z59 (z50 z30 (z44 (z49 z186 (z34 (z24 z40 (z25 z311 (z33 z560 (z19 (z6 z238 (z5 z156 (z2 z60 z197))) z52)))) z174)) (z49 z631 (z34 (z24
  z40 (z25 z13 (z33 z560 (z19 (z6 z104 (z5 z156 (z2 z60 z197))) z52)))) z84)))) z212)) (z82 z395 (z59 (z101 z395 (z50 z30 (z44 z30 (z49 z631 (z34 (z57 z631
  (z24 z40 (z25 z40 (z33 z560 (z19 (z38 z560 (z6 z104 (z5 z156 z224))) z52))))) z84))))) z134)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case449 : Valid 0x300180000310184012006 0x2004c02606f00a82680e8078 := ⟨t449, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t450 : Tree 13 :=
  (z123 (z96 (z82 z74 (z59 (z50 (z49 z67 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 (z22 z371 (z12 (z21 z117 (z20 z399 (z16 (z71 z185 (z62 (.S 1 5
  0xca930) (z58 z275 z131))) z42))) z372)) (z12 (z21 z117 (z20 z76 (z16 (z71 z185 (z62 z351 (z58 z275 z131))) z42))) z41))) z165)) (z19 (z17 z132 (z15 z14
  (z12 (z21 z117 (z20 z78 (z16 (z71 z185 (z62 z202 (z58 z275 z131))) z42))) z41))) z52))) (z57 z169 z107))) (z44 (z49 z186 (z34 (z24 z13 (z25 (z33 z184 (z19
  (z17 z37 (z15 z400 (z12 (z21 z56 (z20 z437 (z16 (z71 z125 (z62 (.S 1 5 0xc9830) (z58 z275 z131))) z42))) z41))) z165)) (z19 (z17 z37 (z15 z14 (z12 (z21
  z56 (z20 z78 (z16 (z71 z125 (z62 z202 (z58 z275 z131))) z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56
  (z16 (z71 z125 (z62 z125 (z58 z275 z131))) z42))) z41))) z52))) z84))) (z101 z183 z149))) (z81 (z82 z206 (z59 (z50 z30 (z44 (z49 z186 (z34 (z24 z40 (z25
  z311 (z19 (z17 z51 (z15 z293 (z12 (z21 z65 (z20 z312 (z16 (z71 z144 (z62 z483 (z58 z275 z131))) z42))) z41))) z52))) z174)) (z34 (z24 z40 (z25 z13 (z19
  (z17 z51 (z15 z37 (z12 (z21 z65 (z20 z56 (z16 (z71 z144 (z62 z125 (z58 z275 z131))) z42))) z41))) z52))) z84))) z212)) (z59 (z50 z30 (z44 z30 (z34 (z24
  z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 (z71 z144 (z62 z144 (z58 z275 z131))) z42))) z41))) z52))) z84))) z134))) (.B 0 6 z189
  z219))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case450 : Valid 0x100180000110184012006 0x2802602f02a80680e8038 := ⟨t450, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 2000000 in
def t451 : Tree 13 :=
  (.B 1 6 (z140 z294 (z123 (z96 z74 (z81 (z82 z206 (z59 (z50 z67 (z44 (.S 1 5 0x87630) (z34 (z24 z73 (z25 (.S 1 5 0x97630) (z19 (z17 z92 (z15 (.S 1 5
  0xa7630) (z12 (z21 z130 (z20 (.S 1 5 0xb7630) (z16 (z71 z181 (z62 (.S 1 5 0xc7630) (z58 z275 z131))) z42))) z41))) z52))) z84))) z212)) (z59 (z50 z67 (z44
  z30 (z34 (z24 z73 (z25 z40 (z19 (z17 z92 (z15 z51 (z12 (z21 z130 (z20 z65 (z16 (z71 z181 (z62 z144 (z58 z275 z131))) z42))) z41))) z52))) z84))) z134)))
  z309)) (z123 (z96 z74 (z81 z74 (z59 (z50 z67 (z44 z67 (z34 (z24 z73 (z25 z73 (z19 (z17 z92 (z15 z92 (z12 (z21 z130 (z20 z130 (z16 (z71 z181 (z62 z181 (z58
  z275 z131))) z42))) z41))) z52))) z84))) z134))) z228))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case451 : Valid 0x180000110084012006 0x1002602f00a8168068038 := ⟨t451, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t452 : Tree 13 :=
  (z140 z47 (z123 (z96 (z82 z170 (z59 (z50 (z49 z227 (z34 (z24 z164 (z25 (z33 z184 (z19 (z17 z132 (z15 (z22 z371 (z12 (z21 z117 (z20 z399 (z16 z68 z42)))
  z372)) (z12 (z21 z117 (z20 z76 (z16 z68 z42))) z41))) z165)) (z19 (z17 z132 (z15 z14 (z12 (z21 z117 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z169
  z107))) (z44 (z49 z186 (z34 (z24 z13 (z25 (z33 z184 (z19 (z17 z37 (z15 z400 (z12 (z21 z56 (z20 z437 (z16 z68 z42))) z41))) z165)) (z19 (z17 z37 (z15 z14
  (z12 (z21 z56 (z20 z78 (z16 z68 z42))) z41))) z52))) z174)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 z68 z42))) z41)))
  z52))) z84))) (z101 z183 z149))) (z81 (z82 z206 (z59 (z50 z30 (z44 (z49 z186 (z34 (z24 z40 (z25 z311 (z19 (z17 z51 (z15 z293 (z12 (z21 z65 (z20 z312 (z16
  z68 z42))) z41))) z52))) z174)) (z34 (z24 z40 (z25 z13 (z19 (z17 z51 (z15 z37 (z12 (z21 z65 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) z212)) (z59 (z50
  z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))) (.B 0 6 z189 z219)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case452 : Valid 0x100280200010184012006 0x1400f01a8068068018 := ⟨t452, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t453 : Tree 13 :=
  (.B 1 6 (z140 z294 (z123 (z96 z74 (z81 (z82 z206 (z59 (z50 z67 (z44 (.S 1 5 0x87630) (z34 (z24 z73 (z25 (.S 1 5 0x97630) (z19 (z17 z92 (z15 (.S 1 5
  0xa7630) (z12 (z21 z130 (z20 (.S 1 5 0xb7630) (z16 z68 z42))) z41))) z52))) z84))) z212)) (z59 (z50 z67 (z44 z30 (z34 (z24 z73 (z25 z40 (z19 (z17 z92 (z15
  z51 (z12 (z21 z130 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))) z309)) (z123 (z96 z74 (z81 z74 (z59 (z50 z67 (z44 z67 (z34 (z24 z73 (z25 z73 (z19
  (z17 z92 (z15 z92 (z12 (z21 z130 (z20 z130 (z16 z68 z42))) z41))) z52))) z84))) z134))) z228))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case453 : Valid 0x280200010084012006 0x1001400f01a8168068018 := ⟨t453, by decide +kernel⟩

def t454 : Tree 13 :=
  (.B 0 5 z278 z336)
theorem case454 : Valid 0x80000010084012006 0x3402f01a8068068018 := ⟨t454, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t455 : Tree 13 :=
  (.B 1 5 (.B 3 5 (.T 1 3 5) (.B 4 5 (.B 2 6 z47 (.B 1 6 (z140 z294 (z123 (z96 z170 (z81 z447 (z59 (z50 z227 (z44 z279 (z34 (z24 z292 (z25 z175 (z19 (z17
  z379 (z15 z153 (z12 (z21 z405 (z20 z152 (z16 z68 z42))) z41))) z52))) z84))) z134))) z309)) (z123 (z96 z170 (z81 z74 (z59 (z50 z227 (z44 z67 (z34 (z24
  z292 (z25 z73 (z19 (z17 z379 (z15 z92 (z12 (z21 z405 (z20 z130 (z16 z68 z42))) z41))) z52))) z84))) z134))) z228))) (.G 4 0x5432))) (.B 4 5 (.B 2 6 z47
  (.B 1 6 z47 (z123 (z96 z170 (z81 z170 (z59 (z50 z227 (z44 z227 (z34 (z24 z292 (z25 z292 (z19 (z17 z379 (z15 z379 (z12 (z21 z405 (z20 z405 (z16 z68 z42)))
  z41))) z52))) z84))) z134))) z228))) (.G 4 0x5421)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case455 : Valid 0x10004012006 0x800f00a80e8028018 := ⟨t455, by decide +kernel⟩

def t456 : Tree 13 :=
  z505
theorem case456 : Valid 0x20000004022006 0x10018008018018 := ⟨t456, by decide +kernel⟩

def t457 : Tree 13 :=
  z376
theorem case457 : Valid 0x20024002006 0x30018008038018 := ⟨t457, by decide +kernel⟩

def t458 : Tree 13 :=
  z301
theorem case458 : Valid 0x40000044002006 0x30038028038018 := ⟨t458, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t459 : Tree 13 :=
  (.B 2 6 (z96 (z50 (z24 z164 (z25 (z17 z132 (z15 (z21 z117 (z20 (z71 z185 (z62 (.S 1 6 0xcba950) (z72 (z58 (.T 3 4 12) z131) z242))) (z32 (z16 z373 z42)
  z143))) (z22 (z12 z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z44 (z24 z13 (z25 (z17 z37 (z15 (z21 z56 (z20 (.S 1 6 0xba9850) (z32 (z16 z373 z42)
  z143))) (z22 (z12 z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z49 (z34 z214 z84) z136))) (z81 (z50 z30 (z44 (z24 z40 (z25 (z17 z51 (z15 (.S 1 6
  0xa98750) (z22 (z12 z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z49 (z34 z214 z84) z136))) (z82 (z59 z259 z134) z163))) (.B 1 6 z376 (z140 (z123 (.T 3
  4 6) z228) z277)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case459 : Valid 0xc0080080084042006 0x70038068038018 := ⟨t459, by decide +kernel⟩

def t460 : Tree 13 :=
  (.T 3 4 5)
theorem case460 : Valid 0x380280180084002006 0x40070038068078018 := ⟨t460, by decide +kernel⟩

def t461 : Tree 13 :=
  z278
theorem case461 : Valid 0x1a0080180084002026 0x240270038068078018 := ⟨t461, by decide +kernel⟩

def t462 : Tree 13 :=
  z632
theorem case462 : Valid 0x180180080180184082006 0x260270038068078038 := ⟨t462, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t463 : Tree 13 :=
  (z123 (.T 3 4 6) (.B 0 6 z189 (z96 (z81 z561 (z82 (z59 z259 (z101 z183 (z28 z48 (z26 z204 (z18 z203 z106))))) (z59 (z101 z183 (z50 (z44 z720 (z49 z30 (z34
  (z57 z169 (z24 z164 (z25 (z33 (z19 z235 (z38 z240 (z28 z48 (z4 z271 (z1 z272 z77))))) (z19 (.P 0xcba9568734210 0xcba9657834210) (z38 z240 (z17 z132 (z15
  (z22 z565 (z12 (.P 0xcb9a568734210 0xcb9a657834210) (z29 z401 (z21 z117 (z20 (z32 (.P 0xca9b786543210 0xc9ba786543210) (z16 (.P 0xca9b568734210
  0xc9ba657834210) (z43 (.T 0 1 11) (z11 (.T 1 9 10) (z97 (.T 1 9 11) z342))))) (z32 (z16 z373 z42) z143)))))) (z22 (z12 z287 z41) z124)))))) (z33 (z19 z235
  z52) z121)))) (z57 z169 (z28 z48 (z9 z201 (z7 z243 z79))))))) (z44 (z24 z13 (z25 (z17 z37 (z15 (z21 z56 (z20 (z71 z125 (z62 (.S 1 6 0xcba980) (z72 (z58
  (.T 3 4 12) z131) z242))) (z32 (z16 z373 z42) z143))) (z22 (z12 z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z49 (z34 z214 z84) z136)))) (z101 z183 (z28
  z48 (z26 z204 (z18 z203 z106))))))) (z81 (z50 z30 (z44 (z24 z40 (z25 (z17 z51 (z15 (z21 z65 (z20 (.S 1 6 0xba9870) (z32 (z16 z373 z42) z143))) (z22 (z12
  z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z49 (z34 z214 z84) z136))) (z82 (z59 z259 z134) z163)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case463 : Valid 0x300180080380184002006 0x802602700380680f8038 := ⟨t463, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t464 : Tree 13 :=
  (z123 (.B 0 6 z189 (z96 (z81 z561 (z82 z74 (z59 (.P 0xcba9857634210 0xcba9865734210) (z101 z183 (z50 (z44 z720 (z49 z67 (z34 (.P 0xcba9758634210
  0xcba9685734210) (z57 z169 (z28 z48 (z26 z204 (z18 z203 (z9 z201 (z7 z243 (.H 2711875189256)))))))))) (z44 (z24 z13 (z25 (z17 z37 (z15 (z21 z56 (z20 (z71
  z125 (z62 (.S 1 6 0xcba980) (z72 (z58 (.T 3 4 12) z131) z242))) (z32 (z16 z373 z42) z143))) (z22 (z12 z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z49
  (z34 z214 z84) z136))))))) (z81 (z50 z30 (z44 (z24 z40 (z25 (z17 z51 (z15 (z21 z65 (z20 (.S 1 6 0xba9870) (z32 (z16 z373 z42) z143))) (z22 (z12 z287 z41)
  z124))) (z33 (z19 z235 z52) z121))) (z49 (z34 z214 z84) z136))) (z82 (z59 z259 z134) z163)))) (.B 0 6 z189 (z96 (z59 z74 (z101 z183 (z28 z48 (z26 z204
  (z18 z203 z106))))) (z81 (z50 z30 (z44 (z24 z40 (z25 (z17 z51 (z15 (z21 z65 (z20 (.S 1 6 0xba9870) (z32 (z16 z373 z42) z143))) (z22 (z12 z287 z41) z124)))
  (z33 (z19 z235 z52) z121))) (z49 (z34 z214 z84) z136))) (z82 (z59 z259 z134) z163)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case464 : Valid 0x100180080180184002006 0x2802602702380680f8038 := ⟨t464, by decide +kernel⟩

def t465 : Tree 13 :=
  (.B 1 6 (z96 z74 (z81 (z50 z67 (z44 (z24 z73 (z25 (z17 z92 (z15 (.S 1 6 0xa98760) (z22 (z12 z287 z41) z124))) (z33 (z19 z235 z52) z121))) (z49 (z34 z214
  z84) z136))) (z82 (z59 z259 z134) z163))) (z140 (z123 (.T 3 4 6) z228) z277))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case465 : Valid 0x180080180084002006 0x100260270038168078038 := ⟨t465, by decide +kernel⟩

def t466 : Tree 13 :=
  (.B 4 5 z505 (.B 0 5 z278 (.B 2 6 (.B 1 6 z632 (z140 z47 (z123 z632 (.B 0 6 z189 (z96 (z81 z561 (z82 z170 (z59 z561 (z101 z183 (z28 z48 (z26 z204 (.H
  2502497303000))))))) (z81 (z50 (.P 0xcba9786534210 0xcba9786534210) (z44 (z24 (.P 0xcba8796534210 0xcba7986534210) (z25 z716 (z33 (z19 z235 z52) z121)))
  (z49 (z34 z214 z84) z136))) (z82 (z59 z259 z134) z163))))))) (.B 1 6 (z96 z74 (z81 z634 (z82 (z59 z259 z134) z163))) (z140 (z123 (.T 3 4 6) z228)
  z277)))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case466 : Valid 0x80080080084002006 0x140070138068078018 := ⟨t466, by decide +kernel⟩

def t467 : Tree 13 :=
  (.B 1 5 z301 (.B 3 5 (.B 4 5 (.T 3 4 5) (.G 4 0x5421)) (.G 4 0x5321)))
theorem case467 : Valid 0x80080004002006 0x800700380e8038018 := ⟨t467, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

def t468 : Tree 13 :=
  (.G 4 0x4321)
theorem case468 : Valid 0x4002006 0xf00b8068038018 := ⟨t468, by decide +kernel⟩

def t469 : Tree 13 :=
  z377
theorem case469 : Valid 0x800000200a 0x4000004 := ⟨t469, by decide +kernel⟩

def t470 : Tree 13 :=
  (.P 0xcba9876532410 0xcba9876524310)
theorem case470 : Valid 0x10000000002012 0x800400000c := ⟨t470, by decide +kernel⟩

def t471 : Tree 13 :=
  (.P 0xcba9876543201 0xcba9876543201)
theorem case471 : Valid 0x800a002 0x1000800400001c := ⟨t471, by decide +kernel⟩

def t472 : Tree 13 :=
  z395
theorem case472 : Valid 0x10000012002 0x1000800c00801c := ⟨t472, by decide +kernel⟩

def t473 : Tree 13 :=
  (.P 0xcba9876532401 0xcba9876524301)
theorem case473 : Valid 0x20000000022002 0x1001800c01801c := ⟨t473, by decide +kernel⟩

def t474 : Tree 13 :=
  (.P 0xcba9876510432 0xcba9876521043)
theorem case474 : Valid 0x40020060002002 0x3001800c03801c := ⟨t474, by decide +kernel⟩

def t475 : Tree 13 :=
  (.P 0xcba9876510423 0xcba9876520143)
theorem case475 : Valid 0x800a0020002002 0x7001804c03801c := ⟨t475, by decide +kernel⟩

def t476 : Tree 13 :=
  (.T 2 3 5)
theorem case476 : Valid 0x1c00001200a0042002 0xf009804c03801c := ⟨t476, by decide +kernel⟩

def t477 : Tree 13 :=
  z310
theorem case477 : Valid 0x2e02000200a0042022 0x1000f019804c03801c := ⟨t477, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t478 : Tree 13 :=
  (z140 (.T 2 3 6) (z123 (.B 0 6 z295 (z96 (z81 (z82 (.T 2 3 7) (z59 (z101 z257 (z50 (z44 (z49 (.T 2 3 8) (z34 (z24 z500 (z25 (.S 1 6 0x987650) (z19 (z17
  z334 (z15 (.S 1 6 0xa87650) (z12 (z21 z276 (z20 (.S 1 6 0xb87650) (z16 z68 z42))) z41))) z52))) (z57 z258 z107))) (z49 (.T 2 3 8) (z34 (z24 z500 (z25 (z19
  (z17 z334 (z15 (.S 1 6 0xa97650) (z12 (z21 z276 (z20 (.S 1 6 0xb97650) (z16 z68 z42))) z41))) (z38 z240 z374)) (z19 (z17 z334 (z15 z14 (z12 (z21 z276 (z20
  z78 (z16 z68 z42))) z41))) z52))) (.G 4 0x8431)))) (z44 z446 (z34 (z24 z13 (z25 (.P 0xcba8976540123 0xcba8976540123) (z19 (z17 z37 (z15 (.P
  0xcb98a76540123 0xcb8a976540123) (z12 (z21 z56 (z20 (.P 0xca98b76540123 0xc8ba976540123) (z16 z68 z42))) z41))) z52))) z84)))) (z101 z257 z149))) (z82 (.T
  2 3 7) (z59 (z50 (z44 z30 (z49 (.T 2 3 8) (z34 (z24 z500 (z25 (z19 (z17 z334 (z15 (z12 (z21 z276 (z20 (.S 1 6 0xba9650) (z16 z68 z42))) (z29 z401 z501))
  (z12 (z21 z276 (z20 z76 (z16 z68 z42))) z41))) (z38 z240 z374)) (z19 (z17 z334 (z15 z14 (z12 (z21 z276 (z20 z78 (z16 z68 z42))) z41))) z52))) (.G 4
  0x8431)))) (z44 (z34 (z24 z13 (z25 (z19 (z17 z37 (z15 (.S 1 6 0xa98650) (z12 (z21 z56 (z20 (.S 1 6 0xb98650) (z16 z68 z42))) z41))) (z38 z240 z374)) (z19
  (z17 z37 (z15 z14 (z12 (z21 z56 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z258 z502)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20
  z56 (z16 z68 z42))) z41))) z52))) z84))) (.G 4 0x7431)))) (z81 z446 (z59 (z50 z30 (z44 (.P 0xcba9786540123 0xcba9786540123) (z34 (z24 z40 (z25 (.P
  0xcba8796540123 0xcba7986540123) (z19 (z17 z51 (z15 (.P 0xcb987a6540123 0xcb7a986540123) (z12 (z21 z65 (z20 (.P 0xca987b6540123 0xc7ba986540123) (z16 z68
  z42))) z41))) z52))) z84))) z134)))) (.B 0 6 z295 z219)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case478 : Valid 0x1802c02000201a00c2002 0x1200f019804c03803c := ⟨t478, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t479 : Tree 13 :=
  (z140 (.T 2 3 6) (z123 (z96 (z81 z74 (z82 (.T 2 3 7) (z59 (z50 (z44 z67 (z49 (.T 2 3 8) (z34 (z24 z500 (z25 (z19 (z17 z334 (z15 (z12 (z21 z276 (z20 (z16
  z68 (z43 (.T 0 1 11) (.G 4 0xb420))) (z16 z68 z42))) (z29 z401 z501)) (z12 (z21 z276 (z20 z76 (z16 z68 z42))) z41))) (z38 z240 z374)) (z19 (z17 z334 (z15
  z14 (z12 (z21 z276 (z20 z78 (z16 z68 z42))) z41))) z52))) (.G 4 0x8431)))) (z44 (z34 (z24 z13 (z25 (z19 (z17 z37 (z15 (z12 (z21 z56 (z20 (.S 1 6 0xba9850)
  (z16 z68 z42))) (z29 z401 z501)) (z12 (z21 z56 (z20 z76 (z16 z68 z42))) z41))) (z38 z240 z374)) (z19 (z17 z37 (z15 z14 (z12 (z21 z56 (z20 z78 (z16 z68
  z42))) z41))) z52))) (z57 z258 z502)) (z34 (z24 z13 (z25 z13 (z19 (z17 z37 (z15 z37 (z12 (z21 z56 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (.G 4
  0x7431)))) (z81 (z59 (z50 z30 (z44 (z34 (z24 z40 (z25 (z19 (z17 z51 (z15 (.S 1 6 0xa98750) (z12 (z21 z65 (z20 (.S 1 6 0xb98750) (z16 z68 z42))) z41)))
  (z38 z240 z374)) (z19 (z17 z51 (z15 z14 (z12 (z21 z65 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z258 z502)) (z34 (z24 z40 (z25 z13 (z19 (z17 z51 (z15
  z37 (z12 (z21 z65 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (z101 z257 (.G 4 0x7420))) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51
  (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134))) (.G 4 0x6431)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case479 : Valid 0x1002c02000201a0042002 0x801200f019804c0b803c := ⟨t479, by decide +kernel⟩

def t480 : Tree 13 :=
  (.B 1 6 z446 (z123 (z96 z74 (z81 z645 (z59 (z50 z67 (z44 z646 (z34 (z24 z73 (z25 z648 (z19 (z17 z92 (z15 z650 (z12 (z21 z130 (z20 z652 (z16 z68 z42)))
  z41))) z52))) z84))) z134))) z228))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case480 : Valid 0x2c02000200a0042002 0x1001200f019814c03803c := ⟨t480, by decide +kernel⟩

def t481 : Tree 13 :=
  (.B 0 5 z310 z336)
theorem case481 : Valid 0xc00000200a0042002 0x3002f019804c03801c := ⟨t481, by decide +kernel⟩

def t482 : Tree 13 :=
  (.T 2 3 5)
theorem case482 : Valid 0x1800001200a0002002 0x400f009804c07801c := ⟨t482, by decide +kernel⟩

def t483 : Tree 13 :=
  (.P 0xcba9876541023 0xcba9876540132)
theorem case483 : Valid 0x2a02000200a0002022 0x1400f019804c07801c := ⟨t483, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def t484 : Tree 13 :=
  (.B 1 6 z47 (z140 (.T 2 3 6) (z123 (.B 0 6 z721 (z96 (z81 z170 (z82 (.T 2 3 7) (z59 (z101 z722 (z50 (z44 z227 (z49 (.T 2 3 8) (z34 (z24 z500 (z25 (z19
  (z17 z334 (z15 (z12 (z21 z276 (z20 (z16 z68 (z43 (.T 0 1 11) (.G 4 0xb420))) (z16 z68 z42))) (z29 z401 z501)) (z12 (z21 z276 (z20 z76 (z16 z68 z42)))
  z41))) (z38 z240 z374)) (z19 (z17 z334 (z15 z14 (z12 (z21 z276 (z20 z78 (z16 z68 z42))) z41))) z52))) (.G 4 0x8431)))) (z44 (z34 (z24 z723 (z25 (z19 (z17
  z633 (z15 (z12 (z21 z562 (z20 (.P 0xc765ba9840123 0xc8765ba940123) (z16 z68 z42))) (z29 z401 z501)) (z12 (z21 z562 (z20 z76 (z16 z68 z42))) z41))) (z38
  z240 z374)) (z19 (z17 z633 (z15 z14 (z12 (z21 z562 (z20 z78 (z16 z68 z42))) z41))) z52))) (z57 z258 z502)) (z34 (z24 z723 (z25 z13 (z19 (z17 z633 (z15 z37
  (z12 (z21 z562 (z20 z56 (z16 z68 z42))) z41))) z52))) z84)))) (.G 4 0x7431)))) (z81 (z59 (z50 z30 (z44 (z34 (z24 z40 (z25 (.P 0xcba6598740132
  0xcba7659841023) (z19 (z17 z51 (z15 (.P 0xcb965a8740132 0xcb7a659841023) (z12 (z21 z65 (z20 (.P 0xca965b8740132 0xc7ba659841023) (z16 z68 z42))) z41)))
  z52))) (z57 z258 z502)) (z34 (z24 z40 (z25 z13 (z19 (z17 z51 (z15 z37 (z12 (z21 z65 (z20 z56 (z16 z68 z42))) z41))) z52))) z84))) (z101 z257 (.G 4
  0x7420))) (z59 (z50 z30 (z44 z30 (z34 (z24 z40 (z25 z40 (z19 (z17 z51 (z15 z51 (z12 (z21 z65 (z20 z65 (z16 z68 z42))) z41))) z52))) z84))) z134)))) (.G 4
  0x6431))))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case484 : Valid 0x1002802000201a0002002 0x1600f019804c07803c := ⟨t484, by decide +kernel⟩

def t485 : Tree 13 :=
  (.B 1 6 (z123 (z96 z724 (z81 z653 (z59 (z50 z725 (z44 z654 (z34 (z24 z726 (z25 (.P 0xcba8759640123 0xcba6985740123) (z19 (z17 z727 (z15 (.P
  0xcb9875a640123 0xcb6a985740123) (z12 (z21 z728 (z20 (.P 0xca9875b640123 0xc6ba985740123) (z16 z68 z42))) z41))) z52))) z84))) z134))) (.B 0 6 z295 (.G 4
  0x6420))) (z123 (z96 z724 (z81 z74 (z59 (z50 z725 (z44 z67 (z34 (z24 z726 (z25 z73 (z19 (z17 z727 (z15 z92 (z12 (z21 z728 (z20 z130 (z16 z68 z42))) z41)))
  z52))) z84))) z134))) z228))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case485 : Valid 0x2802000200a0002002 0x1001600f019814c07803c := ⟨t485, by decide +kernel⟩

def t486 : Tree 13 :=
  (.G 4 0x5431)
theorem case486 : Valid 0x800000200a0002002 0x3402f019804c07801c := ⟨t486, by decide +kernel⟩

def t487 : Tree 13 :=
  (.B 1 5 z446 (.B 4 5 (.B 2 6 z721 (.B 1 6 (.P 0xcba9875640123 0xcba9875640123) (z123 (z96 z722 (z81 (.P 0xcba9865740123 0xcba9857640123) (z59 (z50 (.P
  0xcba9765843201 0xcba9587643201) (z44 (.P 0xcba9765840123 0xcba9587640123) (z34 (z24 (.P 0xcba8765943201 0xcba5987643201) (z25 (.P 0xcba8765940123
  0xcba5987640123) (z19 (z17 (.P 0xcb98765a43201 0xcb5a987643201) (z15 (.P 0xcb98765a40123 0xcb5a987640123) (z12 (z21 (.P 0xca98765b43201 0xc5ba987643201)
  (z20 (.P 0xca98765b40123 0xc5ba987640123) (z16 z68 z42))) z41))) z52))) z84))) z134))) z228))) (.G 4 0x5421)))
set_option maxHeartbeats 8800000 in
set_option maxRecDepth 7000 in
theorem case487 : Valid 0x20020002002 0x800f00980cc03801c := ⟨t487, by decide +kernel⟩

def t488 : Tree 13 :=
  (.B 2 4 z505 (.B 3 4 (.P 0xcba9876524310 0xcba9876532410) (.G 4 0x4320)))
theorem case488 : Valid 0x2002 0x3003802c03801c := ⟨t488, by decide +kernel⟩

def t489 : Tree 13 :=
  (.B 0 2 z376 (.B 0 3 z644 (.B 1 2 (.P 0xcba9876543021 0xcba9876543102) (.B 1 3 (.P 0xcba9876542031 0xcba9876541302) (.B 2 3 (.P 0xcba9876541032
  0xcba9876541032) (.G 4 0x3210))))))
theorem case489 : Valid 0x0 0x2002 := ⟨t489, by decide +kernel⟩

end FirstTemplate

namespace FirstTemplate

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 5000 in
theorem allCases : Valid 0 0 :=
  (joinCase 0 1 (joinCase 0 2 (joinCase 0 3 (joinCase 1 2 case1 (joinCase 1 3 case2 (joinCase 1 4 (joinCase 2 3 case3 (joinCase 2 4 (joinCase 2 5 (joinCase
  1 5 case4 (joinCase 3 5 case5 case6)) case7) (joinCase 3 4 case8 (joinCase 2 5 (joinCase 1 5 (joinCase 3 5 case9 (joinCase 4 5 case10 (joinCase 0 5 case11
  (joinCase 2 6 (joinCase 1 6 case12 case13) case14)))) case15) case16)))) case17))) (joinCase 0 4 case18 (joinCase 1 2 case19 (joinCase 1 3 (joinCase 1 4
  case20 (joinCase 2 3 (joinCase 2 4 case21 (joinCase 3 4 case22 (joinCase 2 5 case23 case24))) (joinCase 2 4 (joinCase 3 4 (joinCase 2 5 (joinCase 1 5
  (joinCase 3 5 case25 (joinCase 4 5 case26 (joinCase 0 5 case27 (joinCase 2 6 (joinCase 1 6 (joinCase 3 6 case28 (joinCase 4 6 case29 (joinCase 0 6 case30
  (joinCase 2 7 case31 (joinCase 1 7 case32 (joinCase 3 7 (joinCase 4 7 case33 (joinCase 0 7 (joinCase 2 8 case34 (joinCase 1 8 case35 (joinCase 3 8
  (joinCase 4 8 case36 (joinCase 0 8 (joinCase 2 9 case37 (joinCase 1 9 case38 (joinCase 3 9 case39 (joinCase 4 9 case40 case41)))) (joinCase 2 9 case42
  (joinCase 1 9 case43 (joinCase 3 9 case44 (joinCase 4 9 (joinCase 0 9 case45 (joinCase 2 10 case46 (joinCase 1 10 case47 (joinCase 3 10 case48 (joinCase 4
  10 case49 case50))))) case51)))))) (joinCase 4 8 (joinCase 0 8 case52 (joinCase 2 9 case53 (joinCase 1 9 case54 (joinCase 3 9 case55 (joinCase 4 9 case56
  (joinCase 0 9 case57 case58)))))) case59)))) (joinCase 2 8 case60 (joinCase 1 8 case61 (joinCase 3 8 (joinCase 4 8 case62 case63) (joinCase 4 8 (joinCase
  0 8 case64 (joinCase 2 9 case65 (joinCase 1 9 case66 (joinCase 3 9 case67 (joinCase 4 9 case68 (joinCase 0 9 (joinCase 2 10 case69 (joinCase 1 10 case70
  (joinCase 3 10 case71 (joinCase 4 10 case72 (joinCase 0 10 case73 case74))))) case75)))))) case76)))))) case77)))))) (joinCase 3 6 (joinCase 4 6 case78
  (joinCase 0 6 case79 (joinCase 2 7 case80 (joinCase 1 7 (joinCase 3 7 case81 (joinCase 4 7 (joinCase 0 7 case82 (joinCase 2 8 case83 (joinCase 1 8 case84
  (joinCase 3 8 (joinCase 4 8 case85 (joinCase 0 8 (joinCase 2 9 case86 (joinCase 1 9 case87 (joinCase 3 9 case88 (joinCase 4 9 (joinCase 0 9 case89 case90)
  case91)))) (joinCase 2 9 case92 (joinCase 1 9 case93 (joinCase 3 9 case94 (joinCase 4 9 case95 case96)))))) (joinCase 4 8 case97 (joinCase 0 8 (joinCase 2
  9 case98 (joinCase 1 9 case99 (joinCase 3 9 case100 (joinCase 4 9 case101 (joinCase 0 9 case102 case103))))) case104)))))) (joinCase 0 7 case105 (joinCase
  2 8 case106 (joinCase 1 8 case107 (joinCase 3 8 (joinCase 4 8 case108 (joinCase 0 8 case109 (joinCase 2 9 case110 (joinCase 1 9 case111 (joinCase 3 9
  case112 (joinCase 4 9 case113 case114)))))) (joinCase 4 8 (joinCase 0 8 (joinCase 2 9 case115 (joinCase 1 9 case116 (joinCase 3 9 case117 (joinCase 4 9
  case118 case119)))) (joinCase 2 9 case120 (joinCase 1 9 case121 (joinCase 3 9 case122 (joinCase 4 9 case123 (joinCase 0 9 case124 case125))))))
  case126))))))) (joinCase 3 7 case127 (joinCase 4 7 (joinCase 0 7 (joinCase 2 8 case128 (joinCase 1 8 case129 (joinCase 3 8 case130 (joinCase 4 8 (joinCase
  0 8 case131 (joinCase 2 9 case132 (joinCase 1 9 case133 (joinCase 3 9 case134 (joinCase 4 9 case135 (joinCase 0 9 case136 case137)))))) case138))))
  (joinCase 2 8 case139 (joinCase 1 8 case140 (joinCase 3 8 case141 (joinCase 4 8 (joinCase 0 8 case142 (joinCase 2 9 case143 (joinCase 1 9 case144
  (joinCase 3 9 case145 (joinCase 4 9 case146 (joinCase 0 9 case147 case148)))))) (joinCase 0 8 case149 case150)))))) case151)))))) (joinCase 4 6 case152
  (joinCase 0 6 case153 (joinCase 2 7 case154 (joinCase 1 7 (joinCase 3 7 case155 (joinCase 4 7 case156 (joinCase 0 7 case157 (joinCase 2 8 case158
  (joinCase 1 8 case159 (joinCase 3 8 (joinCase 4 8 case160 (joinCase 0 8 (joinCase 2 9 case161 (joinCase 1 9 case162 (joinCase 3 9 case163 (joinCase 4 9
  case164 case165)))) (joinCase 2 9 case166 (joinCase 1 9 case167 (joinCase 3 9 case168 (joinCase 4 9 case169 case170)))))) case171)))))) (joinCase 3 7
  (joinCase 4 7 case172 (joinCase 0 7 (joinCase 2 8 case173 (joinCase 1 8 case174 (joinCase 3 8 (joinCase 4 8 case175 (joinCase 0 8 case176 (joinCase 2 9
  case177 (joinCase 1 9 case178 (joinCase 3 9 case179 (joinCase 4 9 (joinCase 0 9 case180 (joinCase 2 10 case181 (joinCase 1 10 case182 (joinCase 3 10
  case183 (joinCase 4 10 case184 case185))))) case186)))))) (joinCase 4 8 (joinCase 0 8 case187 (joinCase 2 9 case188 (joinCase 1 9 case189 (joinCase 3 9
  case190 (joinCase 4 9 case191 (joinCase 0 9 (joinCase 2 10 case192 (joinCase 1 10 case193 (joinCase 3 10 case194 case195))) case196)))))) (joinCase 0 8
  case197 case198))))) (joinCase 2 8 case199 (joinCase 1 8 case200 (joinCase 3 8 (joinCase 4 8 case201 (joinCase 0 8 case202 (joinCase 2 9 case203 (joinCase
  1 9 case204 (joinCase 3 9 case205 (joinCase 4 9 (joinCase 0 9 case206 case207) case208)))))) (joinCase 4 8 (joinCase 0 8 (joinCase 2 9 case209 (joinCase 1
  9 case210 (joinCase 3 9 case211 (joinCase 4 9 case212 (joinCase 0 9 case213 case214))))) (joinCase 2 9 case215 (joinCase 1 9 case216 (joinCase 3 9 case217
  (joinCase 4 9 case218 (joinCase 0 9 (joinCase 2 10 case219 (joinCase 1 10 case220 (joinCase 3 10 case221 (joinCase 4 10 case222 (joinCase 0 10 case223
  case224))))) case225)))))) (joinCase 0 8 (joinCase 2 9 case226 (joinCase 1 9 case227 (joinCase 3 9 case228 (joinCase 4 9 case229 (joinCase 0 9 case230
  case231))))) case232))))))) (joinCase 4 7 (joinCase 0 7 (joinCase 2 8 case233 (joinCase 1 8 case234 (joinCase 3 8 case235 (joinCase 4 8 case236 (joinCase
  0 8 (joinCase 2 9 case237 (joinCase 1 9 case238 (joinCase 3 9 case239 (joinCase 4 9 case240 (joinCase 0 9 case241 (joinCase 2 10 case242 (joinCase 1 10
  case243 (joinCase 3 10 case244 (joinCase 4 10 case245 (joinCase 0 10 case246 (joinCase 2 11 case247 (joinCase 1 11 case248 (joinCase 3 11 case249
  (joinCase 4 11 case250 (joinCase 0 11 case251 (joinCase 2 12 case252 (joinCase 1 12 case253 (joinCase 4 12 case254 (joinCase 0 12 case255 (joinCase 5 6
  case256 (joinCase 5 7 case257 case258))))))))))))))))))))) case259))))) (joinCase 2 8 case260 (joinCase 1 8 case261 (joinCase 3 8 case262 (joinCase 4 8
  case263 (joinCase 0 8 case264 case265)))))) (joinCase 0 7 case266 case267))))))))) (joinCase 1 6 case268 (joinCase 3 6 (joinCase 4 6 case269 (joinCase 0 6
  (joinCase 2 7 case270 (joinCase 1 7 case271 (joinCase 3 7 case272 (joinCase 4 7 (joinCase 0 7 case273 (joinCase 2 8 case274 (joinCase 1 8 case275
  (joinCase 3 8 case276 (joinCase 4 8 case277 case278))))) case279)))) (joinCase 2 7 case280 (joinCase 1 7 case281 (joinCase 3 7 (joinCase 4 7 case282
  (joinCase 0 7 case283 (joinCase 2 8 case284 (joinCase 1 8 case285 (joinCase 3 8 case286 (joinCase 4 8 (joinCase 0 8 case287 (joinCase 2 9 case288
  (joinCase 1 9 case289 (joinCase 3 9 case290 (joinCase 4 9 case291 case292))))) case293)))))) (joinCase 4 7 (joinCase 0 7 case294 (joinCase 2 8 case295
  (joinCase 1 8 case296 (joinCase 3 8 case297 (joinCase 4 8 case298 (joinCase 0 8 (joinCase 2 9 case299 (joinCase 1 9 case300 (joinCase 3 9 case301
  (joinCase 4 9 case302 (joinCase 0 9 case303 (joinCase 2 10 case304 (joinCase 1 10 case305 (joinCase 3 10 case306 (joinCase 4 10 case307 (joinCase 0 10
  case308 (joinCase 2 11 case309 (joinCase 1 11 case310 (joinCase 3 11 case311 (joinCase 4 11 case312 (joinCase 2 12 case313 (joinCase 1 12 case314
  (joinCase 3 12 case315 (joinCase 4 12 case316 (joinCase 5 6 case317 case318))))))))))))))))))) case319)))))) (joinCase 0 7 (joinCase 2 8 case320 (joinCase
  1 8 case321 (joinCase 3 8 case322 (joinCase 4 8 case323 (joinCase 0 8 case324 case325))))) case326))))))) (joinCase 4 6 case327 (joinCase 0 6 case328
  case329)))))))) (joinCase 3 5 case330 (joinCase 4 5 case331 (joinCase 0 5 case332 (joinCase 2 6 (joinCase 1 6 case333 (joinCase 3 6 case334 (joinCase 4 6
  case335 (joinCase 0 6 case336 (joinCase 2 7 case337 (joinCase 1 7 (joinCase 3 7 case338 (joinCase 4 7 case339 (joinCase 0 7 case340 (joinCase 2 8 case341
  (joinCase 1 8 case342 (joinCase 3 8 case343 (joinCase 4 8 case344 case345))))))) case346)))))) (joinCase 1 6 (joinCase 3 6 case347 (joinCase 4 6 case348
  (joinCase 0 6 case349 (joinCase 2 7 case350 (joinCase 1 7 case351 (joinCase 3 7 (joinCase 4 7 case352 (joinCase 0 7 case353 (joinCase 2 8 case354
  (joinCase 1 8 case355 (joinCase 3 8 case356 (joinCase 4 8 (joinCase 0 8 case357 (joinCase 2 9 case358 (joinCase 1 9 case359 (joinCase 3 9 case360
  (joinCase 4 9 case361 (joinCase 0 9 case362 case363)))))) case364)))))) case365)))))) case366)))))) case367) (joinCase 2 5 (joinCase 1 5 case368 (joinCase
  3 5 (joinCase 4 5 case369 (joinCase 0 5 case370 (joinCase 2 6 (joinCase 1 6 case371 (joinCase 3 6 (joinCase 4 6 case372 (joinCase 0 6 case373 (joinCase 2
  7 case374 (joinCase 1 7 (joinCase 3 7 case375 (joinCase 4 7 (joinCase 0 7 case376 (joinCase 2 8 case377 (joinCase 1 8 case378 (joinCase 3 8 case379
  case380)))) case381)) case382)))) case383)) (joinCase 1 6 (joinCase 3 6 case384 (joinCase 4 6 (joinCase 0 6 case385 (joinCase 2 7 case386 (joinCase 1 7
  case387 (joinCase 3 7 (joinCase 4 7 (joinCase 0 7 case388 case389) case390) case391)))) case392)) (joinCase 3 6 (joinCase 4 6 (joinCase 0 6 case393
  case394) case395) case396))))) case397)) (joinCase 1 5 case398 (joinCase 3 5 (joinCase 4 5 case399 case400) case401)))) (joinCase 3 4 case402 (joinCase 2
  5 (joinCase 1 5 (joinCase 3 5 case403 (joinCase 4 5 (joinCase 0 5 case404 (joinCase 2 6 (joinCase 1 6 (joinCase 3 6 case405 (joinCase 4 6 (joinCase 0 6
  case406 (joinCase 2 7 (joinCase 1 7 case407 (joinCase 3 7 case408 case409)) case410)) case411)) (joinCase 3 6 (joinCase 4 6 (joinCase 0 6 case412
  (joinCase 2 7 (joinCase 1 7 case413 (joinCase 3 7 (joinCase 0 7 case414 (joinCase 2 8 case415 case416)) case417)) case418)) (joinCase 0 6 case419
  (joinCase 2 7 (joinCase 1 7 case420 (joinCase 3 7 (joinCase 4 7 case421 (joinCase 0 7 case422 (joinCase 2 8 case423 case424))) case425)) case426)))
  case427)) case428)) case429)) (joinCase 3 5 (joinCase 4 5 (joinCase 0 5 case430 (joinCase 2 6 (joinCase 1 6 case431 (joinCase 3 6 (joinCase 4 6 (joinCase
  0 6 case432 (joinCase 2 7 (joinCase 1 7 case433 (joinCase 3 7 case434 case435)) case436)) (joinCase 0 6 case437 (joinCase 2 7 (joinCase 1 7 case438
  (joinCase 3 7 case439 case440)) case441))) case442)) case443)) (joinCase 0 5 case444 (joinCase 2 6 (joinCase 1 6 case445 (joinCase 3 6 (joinCase 4 6
  case446 (joinCase 0 6 case447 (joinCase 2 7 case448 case449))) case450)) case451))) (joinCase 4 5 (joinCase 2 6 case452 case453) case454))) case455)))))
  (joinCase 1 4 case456 (joinCase 2 3 case457 (joinCase 2 4 case458 (joinCase 3 4 (joinCase 2 5 (joinCase 1 5 case459 (joinCase 3 5 (joinCase 4 5 case460
  (joinCase 0 5 case461 (joinCase 2 6 (joinCase 1 6 case462 (joinCase 3 6 case463 case464)) case465))) case466)) case467) case468)))))))) (joinCase 0 3
  case469 (joinCase 0 4 case470 (joinCase 1 2 case471 (joinCase 1 3 case472 (joinCase 1 4 case473 (joinCase 2 3 (joinCase 2 4 case474 (joinCase 3 4 case475
  (joinCase 2 5 (joinCase 1 5 (joinCase 3 5 case476 (joinCase 4 5 (joinCase 0 5 case477 (joinCase 2 6 (joinCase 1 6 case478 case479) case480)) case481))
  (joinCase 3 5 case482 (joinCase 4 5 (joinCase 0 5 case483 (joinCase 2 6 case484 case485)) case486))) case487))) case488))))))) case489)

end FirstTemplate

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact FirstTemplate.from_check FirstTemplate.allCases
