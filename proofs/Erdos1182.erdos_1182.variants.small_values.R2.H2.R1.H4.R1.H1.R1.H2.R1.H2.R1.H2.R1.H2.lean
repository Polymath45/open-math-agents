import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Polymath45
-- H2 := let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m   let decode (n i:Nat):Nat:=n/16^i%16   let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]   let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)   let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]   let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length   let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length   let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length   let allow (x:Nat):Bool:=    pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)   let residual (m:Fin 2)(x:Nat):Bool:=    if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))   let edgeK (x i j:Nat):Bool:=    if i=13 then if j=13 then false else x.testBit j    else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)   let validK (m:Fin 2)(x n:Nat):Bool:=    let f:=(List.range 12).map (decode n)    decide f.Nodup && f.all (fun i=>decide (i<14)) &&    (List.range 12).all (fun i=>(List.range 12).all (fun j=>        !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||        !edgeK x (decode n i) (decode n j)))   ∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true →     residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true


/-!
Each pair (y,n) certifies a placement n with the larger neighborhood y.
All masks x contained in y therefore use the same placement. We check
each placement once and separately verify coverage of each interval.
For the two targets we use 96 and 65 entries, respectively.
-/

namespace GridExtension
abbrev targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
abbrev decode (n i:Nat):Nat:=n/16^i%16
abbrev baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
abbrev baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
abbrev pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
abbrev countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
abbrev countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
abbrev countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
abbrev allow (x:Nat):Bool:=
     pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)
abbrev residual (m:Fin 2)(x:Nat):Bool:=
     if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))
abbrev edgeK (x i j:Nat):Bool:=
     if i=13 then if j=13 then false else x.testBit j
     else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
abbrev validK (m:Fin 2)(x n:Nat):Bool:=
     let f:=(List.range 12).map (decode n)
     decide f.Nodup && f.all (fun i=>decide (i<14)) &&
     (List.range 12).all (fun i=>(List.range 12).all (fun j=>
         !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||
         !edgeK x (decode n i) (decode n j)))

abbrev Checked (m : Fin 2) (s : List (Nat × Nat)) : Prop :=
  ∀ e ∈ s, validK m e.1 e.2 = true

abbrev Route (m : Fin 2) (s : List (Nat × Nat)) (x : Nat) : Prop :=
  allow x = true → residual m x = true ∨ ∃ e ∈ s, x &&& e.1 = x

abbrev Window (m : Fin 2) (s : List (Nat × Nat)) (lo len : Nat) : Prop :=
  ∀ j ∈ List.range len, Route m s (lo+j)

theorem adjacent {m s lo a b} (l : Window m s lo a) (r : Window m s (lo+a) b) :
    Window m s lo (a+b) := by
  intro j hj
  have := List.mem_range.mp hj
  by_cases h : j < a
  · exact l j (List.mem_range.mpr h)
  · have hr := r (j-a) (List.mem_range.mpr (by omega))
    rwa [show lo+a+(j-a)=lo+j by omega] at hr

theorem append {m s t} (p : Checked m s) (q : Checked m t) : Checked m (s ++ t) := by
  intro e he
  exact (List.mem_append.mp he).elim (p e) (q e)

theorem useTable {m s} (checked : Checked m s) (covered : Window m s 0 8192)
    (x : Nat) (hx : x < 8192) (ha : allow x = true) :
    residual m x = true ∨ ∃ y n : Nat, x &&& y = x ∧ validK m y n = true := by
  have h := covered x (List.mem_range.mpr hx)
  rw [Nat.zero_add] at h
  rcases h ha with hr | ⟨e,he,hx'⟩
  · exact Or.inl hr
  · exact Or.inr ⟨e.1,e.2,hx',checked e he⟩

def s0_0 : List (Nat × Nat) :=
  [(0xa78,0x6281c75a3d40),
   (0xab8,0x7281c65a3d40),
   (0xad8,0x7281c56a3d40),
   (0xae8,0x7281c46a3d50),
   (0xaf0,0x2176d85c4a30),
   (0xb38,0x8271c65a3d40),
   (0xb58,0x8271c56a3d40),
   (0xb68,0x8271c46a3d50)]
set_option maxHeartbeats 6000000 in
theorem hs0_0 : Checked 0 s0_0 := by decide +kernel

def s0_1 : List (Nat × Nat) :=
  [(0xb70,0x2186d75c4a30),
   (0xb98,0x8261c57a3d40),
   (0xba8,0x8261c47a3d50),
   (0xbb0,0x2187d65c4a30),
   (0xbc8,0x8251c47a3d60),
   (0xbd0,0x2187d56c4a30),
   (0xbe0,0x2187d46c5a30),
   (0xc72,0x6083c7591d42)]
set_option maxHeartbeats 6000000 in
theorem hs0_1 : Checked 0 s0_1 := by decide +kernel

def s0_2 : List (Nat × Nat) :=
  [(0xcb2,0x7083c6591d42),
   (0xcd2,0x7083c5691d42),
   (0xce2,0x7083c4691d52),
   (0xcf0,0x376d85c4912),
   (0xd32,0x8073c6591d42),
   (0xd52,0x8073c5691d42),
   (0xd62,0x8073c4691d52),
   (0xd70,0x386d75c4912)]
set_option maxHeartbeats 6000000 in
theorem hs0_2 : Checked 0 s0_2 := by decide +kernel

def s0_3 : List (Nat × Nat) :=
  [(0xd92,0x8063c5791d42),
   (0xda2,0x8063c4791d52),
   (0xdb0,0x387d65c4912),
   (0xdc2,0x8053c4791d62),
   (0xdd0,0x387d56c4912),
   (0xde0,0x387d46c5912),
   (0x1274,0x6380b75a2d41),
   (0x12b4,0x7380b65a2d41)]
set_option maxHeartbeats 6000000 in
theorem hs0_3 : Checked 0 s0_3 := by decide +kernel

def s0_4 : List (Nat × Nat) :=
  [(0x12d4,0x7380b56a2d41),
   (0x12e4,0x7380b46a2d51),
   (0x12f0,0x3076d85b4a21),
   (0x1334,0x8370b65a2d41),
   (0x1354,0x8370b56a2d41),
   (0x1364,0x8370b46a2d51),
   (0x1370,0x3086d75b4a21),
   (0x1394,0x8360b57a2d41)]
set_option maxHeartbeats 6000000 in
theorem hs0_4 : Checked 0 s0_4 := by decide +kernel

def s0_5 : List (Nat × Nat) :=
  [(0x13a4,0x8360b47a2d51),
   (0x13b0,0x3087d65b4a21),
   (0x13c4,0x8350b47a2d61),
   (0x13d0,0x3087d56b4a21),
   (0x13e0,0x3087d46b5a21),
   (0x1471,0x6182b7590d43),
   (0x14b1,0x7182b6590d43),
   (0x14d1,0x7182b5690d43)]
set_option maxHeartbeats 6000000 in
theorem hs0_5 : Checked 0 s0_5 := by decide +kernel

def s0_6 : List (Nat × Nat) :=
  [(0x14e1,0x7182b4690d53),
   (0x14f0,0x1276d85b4903),
   (0x1531,0x8172b6590d43),
   (0x1551,0x8172b5690d43),
   (0x1561,0x8172b4690d53),
   (0x1570,0x1286d75b4903),
   (0x1591,0x8162b5790d43),
   (0x15a1,0x8162b4790d53)]
set_option maxHeartbeats 6000000 in
theorem hs0_6 : Checked 0 s0_6 := by decide +kernel

def s0_7 : List (Nat × Nat) :=
  [(0x15b0,0x1287d65b4903),
   (0x15c1,0x8152b4790d63),
   (0x15d0,0x1287d56b4903),
   (0x15e0,0x1287d46b5903),
   (0xa3e,0x87654a1dbc3),
   (0xa5e,0x87564a1dbc3),
   (0xa6e,0x87465a1dbc3),
   (0xa9e,0x86574a1dbc3)]
set_option maxHeartbeats 6000000 in
theorem hs0_7 : Checked 0 s0_7 := by decide +kernel

def s0_8 : List (Nat × Nat) :=
  [(0xaae,0x86475a1dbc3),
   (0xace,0x85476a1dbc3),
   (0xb1e,0x76584a1dbc3),
   (0xb2e,0x76485a1dbc3),
   (0xb4e,0x75486a1dbc3),
   (0xb8e,0x65487a1dbc3),
   (0xc3b,0x28765493dbc1),
   (0xc5b,0x28756493dbc1)]
set_option maxHeartbeats 6000000 in
theorem hs0_8 : Checked 0 s0_8 := by decide +kernel

def s0_9 : List (Nat × Nat) :=
  [(0xc6b,0x28746593dbc1),
   (0xc9b,0x28657493dbc1),
   (0xcab,0x28647593dbc1),
   (0xccb,0x28547693dbc1),
   (0xd1b,0x27658493dbc1),
   (0xd2b,0x27648593dbc1),
   (0xd4b,0x27548693dbc1),
   (0xd8b,0x26548793dbc1)]
set_option maxHeartbeats 6000000 in
theorem hs0_9 : Checked 0 s0_9 := by decide +kernel

def s0_10 : List (Nat × Nat) :=
  [(0x123d,0x187654b3d9a2),
   (0x125d,0x187564b3d9a2),
   (0x126d,0x187465b3d9a2),
   (0x129d,0x186574b3d9a2),
   (0x12ad,0x186475b3d9a2),
   (0x12cd,0x185476b3d9a2),
   (0x131d,0x176584b3d9a2),
   (0x132d,0x176485b3d9a2)]
set_option maxHeartbeats 6000000 in
theorem hs0_10 : Checked 0 s0_10 := by decide +kernel

def s0_11 : List (Nat × Nat) :=
  [(0x134d,0x175486b3d9a2),
   (0x138d,0x165487b3d9a2),
   (0xa0f,0x876542a1d3c),
   (0x1417,0x847653cdab09),
   (0x1427,0x857643cdab09),
   (0x1447,0x867543cdab09),
   (0x1487,0x876543cdab09),
   (0x1507,0x786543cdab09)]
set_option maxHeartbeats 6000000 in
theorem hs0_11 : Checked 0 s0_11 := by decide +kernel

def table0 : List (Nat × Nat) :=
  (((s0_0 ++ (s0_1 ++ s0_2)) ++ (s0_3 ++ (s0_4 ++ s0_5))) ++ ((s0_6 ++ (s0_7 ++ s0_8)) ++ (s0_9 ++ (s0_10 ++ s0_11))))

theorem pass0 : Checked 0 table0 :=
  (append (append (append hs0_0 (append hs0_1 hs0_2)) (append hs0_3 (append hs0_4 hs0_5))) (append (append hs0_6 (append hs0_7 hs0_8)) (append hs0_9 (append hs0_10 hs0_11))))

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_0 : Window 0 table0 0 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_1 : Window 0 table0 256 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_2 : Window 0 table0 512 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_3 : Window 0 table0 768 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_4 : Window 0 table0 1024 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_5 : Window 0 table0 1280 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_6 : Window 0 table0 1536 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_7 : Window 0 table0 1792 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_8 : Window 0 table0 2048 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_9 : Window 0 table0 2304 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_10 : Window 0 table0 2560 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_11 : Window 0 table0 2816 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_12 : Window 0 table0 3072 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_13 : Window 0 table0 3328 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_14 : Window 0 table0 3584 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_15 : Window 0 table0 3840 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_16 : Window 0 table0 4096 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_17 : Window 0 table0 4352 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_18 : Window 0 table0 4608 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_19 : Window 0 table0 4864 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_20 : Window 0 table0 5120 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_21 : Window 0 table0 5376 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_22 : Window 0 table0 5632 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_23 : Window 0 table0 5888 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_24 : Window 0 table0 6144 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_25 : Window 0 table0 6400 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_26 : Window 0 table0 6656 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_27 : Window 0 table0 6912 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_28 : Window 0 table0 7168 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_29 : Window 0 table0 7424 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_30 : Window 0 table0 7680 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w0_31 : Window 0 table0 7936 256 := by decide +kernel

theorem cover0 : Window 0 table0 0 8192 :=
  (@adjacent 0 table0 0 4096 4096 (@adjacent 0 table0 0 2048 2048 (@adjacent 0 table0 0 1024 1024 (@adjacent 0 table0 0 512 512 (@adjacent 0 table0 0 256 256 w0_0 w0_1) (@adjacent 0 table0 512 256 256 w0_2 w0_3)) (@adjacent 0 table0 1024 512 512 (@adjacent 0 table0 1024 256 256 w0_4 w0_5) (@adjacent 0 table0 1536 256 256 w0_6 w0_7))) (@adjacent 0 table0 2048 1024 1024 (@adjacent 0 table0 2048 512 512 (@adjacent 0 table0 2048 256 256 w0_8 w0_9) (@adjacent 0 table0 2560 256 256 w0_10 w0_11)) (@adjacent 0 table0 3072 512 512 (@adjacent 0 table0 3072 256 256 w0_12 w0_13) (@adjacent 0 table0 3584 256 256 w0_14 w0_15)))) (@adjacent 0 table0 4096 2048 2048 (@adjacent 0 table0 4096 1024 1024 (@adjacent 0 table0 4096 512 512 (@adjacent 0 table0 4096 256 256 w0_16 w0_17) (@adjacent 0 table0 4608 256 256 w0_18 w0_19)) (@adjacent 0 table0 5120 512 512 (@adjacent 0 table0 5120 256 256 w0_20 w0_21) (@adjacent 0 table0 5632 256 256 w0_22 w0_23))) (@adjacent 0 table0 6144 1024 1024 (@adjacent 0 table0 6144 512 512 (@adjacent 0 table0 6144 256 256 w0_24 w0_25) (@adjacent 0 table0 6656 256 256 w0_26 w0_27)) (@adjacent 0 table0 7168 512 512 (@adjacent 0 table0 7168 256 256 w0_28 w0_29) (@adjacent 0 table0 7680 256 256 w0_30 w0_31)))))

def s1_0 : List (Nat × Nat) :=
  [(0xa7c,0x8651c7403d2a),
   (0xabc,0x8751c6403d2a),
   (0xadc,0x8761c5403d2a),
   (0xaec,0x8761c4503d2a),
   (0xb3c,0x7851c6403d2a),
   (0xb5c,0x7861c5403d2a),
   (0xb6c,0x7861c4503d2a),
   (0xb9c,0x6871c5403d2a)]
set_option maxHeartbeats 6000000 in
theorem hs1_0 : Checked 1 s1_0 := by decide +kernel

def s1_1 : List (Nat × Nat) :=
  [(0xbac,0x6871c4503d2a),
   (0xbcc,0x5871c4603d2a),
   (0xc73,0x8653c7421d09),
   (0xcb3,0x8753c6421d09),
   (0xcd3,0x8763c5421d09),
   (0xce3,0x8763c4521d09),
   (0xd33,0x7853c6421d09),
   (0xd53,0x7863c5421d09)]
set_option maxHeartbeats 6000000 in
theorem hs1_1 : Checked 1 s1_1 := by decide +kernel

def s1_2 : List (Nat × Nat) :=
  [(0xd63,0x7863c4521d09),
   (0xd93,0x6873c5421d09),
   (0xda3,0x6873c4521d09),
   (0xdc3,0x5873c4621d09),
   (0x127c,0x8650b7412d3a),
   (0x12bc,0x8750b6412d3a),
   (0x12dc,0x8760b5412d3a),
   (0x12ec,0x8760b4512d3a)]
set_option maxHeartbeats 6000000 in
theorem hs1_2 : Checked 1 s1_2 := by decide +kernel

def s1_3 : List (Nat × Nat) :=
  [(0x133c,0x7850b6412d3a),
   (0x135c,0x7860b5412d3a),
   (0x136c,0x7860b4512d3a),
   (0x139c,0x6870b5412d3a),
   (0x13ac,0x6870b4512d3a),
   (0x13cc,0x5870b4612d3a),
   (0x1473,0x8652b7430d19),
   (0x14b3,0x8752b6430d19)]
set_option maxHeartbeats 6000000 in
theorem hs1_3 : Checked 1 s1_3 := by decide +kernel

def s1_4 : List (Nat × Nat) :=
  [(0x14d3,0x8762b5430d19),
   (0x14e3,0x8762b4530d19),
   (0x1533,0x7852b6430d19),
   (0x1553,0x7862b5430d19),
   (0x1563,0x7862b4530d19),
   (0x1593,0x6872b5430d19),
   (0x15a3,0x6872b4530d19),
   (0x15c3,0x5872b4630d19)]
set_option maxHeartbeats 6000000 in
theorem hs1_4 : Checked 1 s1_4 := by decide +kernel

def s1_5 : List (Nat × Nat) :=
  [(0xa1f,0x8407652a1d3c),
   (0xa2f,0x8507642a1d3c),
   (0xa4f,0x8607542a1d3c),
   (0xa8f,0x8706542a1d3c),
   (0xb0f,0x7806542a1d3c),
   (0xa3e,0x8547602d9a3c),
   (0xa5e,0x8647502d9a3c),
   (0xa6e,0x8657402d9a3c)]
set_option maxHeartbeats 6000000 in
theorem hs1_5 : Checked 1 s1_5 := by decide +kernel

def s1_6 : List (Nat × Nat) :=
  [(0xa9e,0x8746502d9a3c),
   (0xaae,0x8756402d9a3c),
   (0xace,0x8765402d9a3c),
   (0xb1e,0x7846502d9a3c),
   (0xb2e,0x7856402d9a3c),
   (0xb4e,0x7865402d9a3c),
   (0xb8e,0x6875402d9a3c),
   (0x123d,0x8547613d9a2b)]
set_option maxHeartbeats 6000000 in
theorem hs1_6 : Checked 1 s1_6 := by decide +kernel

def s1_7 : List (Nat × Nat) :=
  [(0x125d,0x8647513d9a2b),
   (0x126d,0x8657413d9a2b),
   (0x129d,0x8746513d9a2b),
   (0x12ad,0x8756413d9a2b),
   (0x12cd,0x8765413d9a2b),
   (0x131d,0x7846513d9a2b),
   (0x132d,0x7856413d9a2b),
   (0x134d,0x7865413d9a2b)]
set_option maxHeartbeats 6000000 in
theorem hs1_7 : Checked 1 s1_7 := by decide +kernel

def s1_8 : List (Nat × Nat) :=
  [(0x138d,0x6875413d9a2b)]
set_option maxHeartbeats 6000000 in
theorem hs1_8 : Checked 1 s1_8 := by decide +kernel

def table1 : List (Nat × Nat) :=
  (((s1_0 ++ s1_1) ++ (s1_2 ++ s1_3)) ++ ((s1_4 ++ s1_5) ++ (s1_6 ++ (s1_7 ++ s1_8))))

theorem pass1 : Checked 1 table1 :=
  (append (append (append hs1_0 hs1_1) (append hs1_2 hs1_3)) (append (append hs1_4 hs1_5) (append hs1_6 (append hs1_7 hs1_8))))

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_0 : Window 1 table1 0 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_1 : Window 1 table1 256 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_2 : Window 1 table1 512 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_3 : Window 1 table1 768 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_4 : Window 1 table1 1024 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_5 : Window 1 table1 1280 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_6 : Window 1 table1 1536 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_7 : Window 1 table1 1792 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_8 : Window 1 table1 2048 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_9 : Window 1 table1 2304 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_10 : Window 1 table1 2560 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_11 : Window 1 table1 2816 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_12 : Window 1 table1 3072 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_13 : Window 1 table1 3328 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_14 : Window 1 table1 3584 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_15 : Window 1 table1 3840 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_16 : Window 1 table1 4096 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_17 : Window 1 table1 4352 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_18 : Window 1 table1 4608 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_19 : Window 1 table1 4864 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_20 : Window 1 table1 5120 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_21 : Window 1 table1 5376 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_22 : Window 1 table1 5632 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_23 : Window 1 table1 5888 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_24 : Window 1 table1 6144 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_25 : Window 1 table1 6400 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_26 : Window 1 table1 6656 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_27 : Window 1 table1 6912 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_28 : Window 1 table1 7168 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_29 : Window 1 table1 7424 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_30 : Window 1 table1 7680 256 := by decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 5000 in
theorem w1_31 : Window 1 table1 7936 256 := by decide +kernel

theorem cover1 : Window 1 table1 0 8192 :=
  (@adjacent 1 table1 0 4096 4096 (@adjacent 1 table1 0 2048 2048 (@adjacent 1 table1 0 1024 1024 (@adjacent 1 table1 0 512 512 (@adjacent 1 table1 0 256 256 w1_0 w1_1) (@adjacent 1 table1 512 256 256 w1_2 w1_3)) (@adjacent 1 table1 1024 512 512 (@adjacent 1 table1 1024 256 256 w1_4 w1_5) (@adjacent 1 table1 1536 256 256 w1_6 w1_7))) (@adjacent 1 table1 2048 1024 1024 (@adjacent 1 table1 2048 512 512 (@adjacent 1 table1 2048 256 256 w1_8 w1_9) (@adjacent 1 table1 2560 256 256 w1_10 w1_11)) (@adjacent 1 table1 3072 512 512 (@adjacent 1 table1 3072 256 256 w1_12 w1_13) (@adjacent 1 table1 3584 256 256 w1_14 w1_15)))) (@adjacent 1 table1 4096 2048 2048 (@adjacent 1 table1 4096 1024 1024 (@adjacent 1 table1 4096 512 512 (@adjacent 1 table1 4096 256 256 w1_16 w1_17) (@adjacent 1 table1 4608 256 256 w1_18 w1_19)) (@adjacent 1 table1 5120 512 512 (@adjacent 1 table1 5120 256 256 w1_20 w1_21) (@adjacent 1 table1 5632 256 256 w1_22 w1_23))) (@adjacent 1 table1 6144 1024 1024 (@adjacent 1 table1 6144 512 512 (@adjacent 1 table1 6144 256 256 w1_24 w1_25) (@adjacent 1 table1 6656 256 256 w1_26 w1_27)) (@adjacent 1 table1 7168 512 512 (@adjacent 1 table1 7168 256 256 w1_28 w1_29) (@adjacent 1 table1 7680 256 256 w1_30 w1_31)))))

end GridExtension

open GridExtension in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  change ∀ (m : Fin 2) (x : Nat), x < 8192 → allow x = true →
    residual m x = true ∨ ∃ y n : Nat, x &&& y = x ∧ validK m y n = true
  intro m x hx ha
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact useTable pass0 cover0 x hx ha
  · exact useTable pass1 cover1 x hx ha
