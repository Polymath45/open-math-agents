import Mathlib.Data.Nat.Digits.Lemmas

/-!
# An arithmetic progression of length 28 with equal, positive digit products

We give a compressed circuit of legal decimal columns. The proof constructs
an arithmetic progression by concatenating walks and repeating cycles,
then checks equality of all 28 prime exponent vectors. Expanding the
integers into decimal notation is unnecessary.
-/

namespace Tour

abbrev Vec := ℕ → ℕ

/-- Prime exponents in the order 2, 3, 5, 7. -/
structure Ex where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Ex.value (e : Ex) : ℕ := 2 ^ e.a * 3 ^ e.b * 5 ^ e.c * 7 ^ e.d

def Ex.plus (e f : Ex) : Ex :=
  ⟨e.a + f.a, e.b + f.b, e.c + f.c, e.d + f.d⟩

def Ex.scale (e : Ex) (m : ℕ) : Ex :=
  ⟨e.a * m, e.b * m, e.c * m, e.d * m⟩

theorem Ex.value_plus (e f : Ex) : (e.plus f).value = e.value * f.value := by
  simp only [Ex.plus, Ex.value, pow_add]
  ac_rfl

theorem Ex.value_pos (e : Ex) : 0 < e.value := by
  unfold Ex.value
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

def factors (n : ℕ) : Ex :=
  if n = 2 then ⟨1,0,0,0⟩ else
  if n = 3 then ⟨0,1,0,0⟩ else
  if n = 4 then ⟨2,0,0,0⟩ else
  if n = 5 then ⟨0,0,1,0⟩ else
  if n = 6 then ⟨1,1,0,0⟩ else
  if n = 7 then ⟨0,0,0,1⟩ else
  if n = 8 then ⟨3,0,0,0⟩ else
  if n = 9 then ⟨0,2,0,0⟩ else ⟨0,0,0,0⟩

theorem value_factors (n : ℕ) (hn : 0 < n) (hn' : n < 10) : (factors n).value = n := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def P (x : ℕ) : ℕ := (Nat.digits 10 x).prod

theorem digit (x : ℕ) (hx : 0 < x) : P x = P (x / 10) * (x % 10) := by
  unfold P
  rw [Nat.digits_def' (by decide : 1 < 10) hx, List.prod_cons, Nat.mul_comm]

/-- A block of decimal columns, in order from the units towards higher places.
A path acts on any remaining upper digits of the first term and common difference. -/
def Path (x y : Vec) (E : ℕ → Ex) (t : Bool) : Prop :=
  ∀ n p : ℕ, ∃ n' p' : ℕ,
    (0 < n → 0 < n') ∧ (0 < p ∨ t = true → 0 < p') ∧
    ∀ i < 28, P (n' + i * p' + x i) = P (n + i * p + y i) * (E i).value

theorem Path.empty (x : Vec) : Path x x (fun _ => ⟨0,0,0,0⟩) false := by
  intro n p
  refine ⟨n, p, fun hn => hn, ?_, ?_⟩
  · simp
  · intro i _
    exact (Nat.mul_one _).symm

theorem Path.append {x y z : Vec} {E F : ℕ → Ex} {t u : Bool}
    (h : Path x y E t) (k : Path y z F u) :
    Path x z (fun i => (E i).plus (F i)) (t || u) := by
  intro n p
  obtain ⟨n₁, p₁, hn₁, hp₁, h₁⟩ := k n p
  obtain ⟨n₂, p₂, hn₂, hp₂, h₂⟩ := h n₁ p₁
  refine ⟨n₂, p₂, fun hn => hn₂ (hn₁ hn), ?_, ?_⟩
  · intro hpos
    rcases hpos with hp | hu
    · exact hp₂ (.inl (hp₁ (.inl hp)))
    · rcases Bool.or_eq_true_iff.mp hu with ht | hu'
      · exact hp₂ (.inr ht)
      · exact hp₂ (.inl (hp₁ (.inr hu')))
  · intro i hi
    rw [h₂ i hi, h₁ i hi, Ex.value_plus, Nat.mul_assoc, Nat.mul_comm (F i).value]

theorem Path.repeat {x : Vec} {E : ℕ → Ex} {t : Bool}
    (h : Path x x E t) (m : ℕ) (hm : 0 < m) :
    Path x x (fun i => (E i).scale m) t := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [Ex.scale] using h
    | succ j =>
      have h' := Path.append (ih (Nat.succ_pos j)) h
      simpa only [Ex.scale, Ex.plus, Nat.mul_succ, Bool.or_self] using h'

theorem Path.edge (x y : Vec) (d s : ℕ)
    (valid : ∀ i < 28, (x i + d + i * s) / 10 = y i ∧ 0 < (x i + d + i * s) % 10)
    (hd : d < 10) (hs : s < 10) (hp : 0 < d) :
    Path x y (fun i => factors ((x i + d + i * s) % 10)) (decide (0 < s)) := by
  intro n p
  refine ⟨10 * n + d % 10, 10 * p + s % 10, ?_, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt hd]
    omega
  · rw [Nat.mod_eq_of_lt hs]
    intro hpos
    rcases hpos with h | h
    · omega
    · have := of_decide_eq_true h
      omega
  · intro i hi
    obtain ⟨hdiv, hmod⟩ := valid i hi
    rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hs]
    have form : 10 * n + d + i * (10 * p + s) + x i =
        10 * (n + i * p) + (x i + d + i * s) := by
      rw [Nat.mul_add i, Nat.mul_left_comm i 10 p, Nat.mul_add 10]
      ac_rfl
    rw [form, digit _ (by omega), value_factors _ hmod (Nat.mod_lt _ (by decide)),
      show (10 * (n + i * p) + (x i + d + i * s)) / 10 = n + i * p + y i by omega,
      show (10 * (n + i * p) + (x i + d + i * s)) % 10 =
        (x i + d + i * s) % 10 by omega]

theorem Path.finish {E : ℕ → Ex}
    (h : Path (fun _ => 0) (fun _ => 0) E true)
    (uniform : ∀ i < 28, E i = E 0) :
    ∃ n p q : ℕ, 0 < n ∧ 0 < p ∧ 0 < q ∧
      ∀ i < 28, (Nat.digits 10 (n + i * p)).prod = q := by
  obtain ⟨n, p, hn, hp, hprod⟩ := h 1 0
  refine ⟨n, p, (E 0).value, hn (by decide), hp (.inr rfl), (E 0).value_pos, ?_⟩
  intro i hi
  have hone : P 1 = 1 := by
    rw [digit _ (by decide), show 1 / 10 = 0 by rfl, P, Nat.digits_zero, List.prod_nil]
    rfl
  change P (n + i * p) = _
  simpa only [Nat.add_zero, Nat.mul_zero, hone, Nat.one_mul, uniform i hi] using hprod i hi

/-- A compact expression for a walk through the carry states.
Repeating a circuit requires just one copy and a positive integer. -/
inductive Walk where
  | edge (x y d s : ℕ)
  | cat (a b : Walk)
  | times (a : Walk) (m : ℕ)

def carry (x : ℕ) : Vec := fun i => x / 32^i % 32

def Walk.src : Walk → ℕ
  | .edge x _ _ _ => x
  | .cat a _ => a.src
  | .times a _ => a.src

def Walk.dst : Walk → ℕ
  | .edge _ y _ _ => y
  | .cat _ b => b.dst
  | .times a _ => a.dst

def Walk.positive : Walk → Bool
  | .edge _ _ _ s => decide (0 < s)
  | .cat a b => a.positive || b.positive
  | .times a _ => a.positive

def Walk.exps : Walk → ℕ → Ex
  | .edge x _ d s, i => factors ((carry x i + d + i*s) % 10)
  | .cat a b, i => (a.exps i).plus (b.exps i)
  | .times a m, i => (a.exps i).scale m

def Walk.ok : Walk → Bool
  | .edge x y d s => decide (d < 10 ∧ s < 10 ∧ 0 < d ∧ ∀ i : ℕ, i < 28 →
      (carry x i + d + i*s)/10 = carry y i ∧ 0 < (carry x i + d + i*s)%10)
  | .cat a b => a.ok && b.ok && decide (a.dst = b.src)
  | .times a m => a.ok && decide (a.src = a.dst) && decide (0 < m)

theorem Walk.sound (a : Walk) (h : a.ok = true) :
    Path (carry a.src) (carry a.dst) a.exps a.positive := by
  induction a with
  | edge x y d s =>
    simp only [Walk.ok, decide_eq_true_eq] at h
    exact Path.edge (carry x) (carry y) d s h.2.2.2 h.1 h.2.1 h.2.2.1
  | cat a b ha hb =>
    simp only [Walk.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    have left := ha h.1.1
    rw [h.2] at left
    exact Path.append left (hb h.1.2)
  | times a m ha =>
    simp only [Walk.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    have loop := ha h.1.1
    rw [← h.1.2] at loop
    rw [Walk.src, Walk.dst, ← h.1.2]
    exact Path.repeat loop m h.2

theorem Walk.realize (a : Walk) (h : a.ok = true)
    (hs : a.src = 0) (ht : a.dst = 0) (hp : a.positive = true)
    (hu : ∀ i : ℕ, i < 28 → a.exps i = a.exps 0) :
    ∃ n p q : ℕ, 0 < n ∧ 0 < p ∧ 0 < q ∧
      ∀ i : ℕ, i < 28 → (Nat.digits 10 (n + i*p)).prod = q := by
  have he : carry 0 = fun _ => 0 := by funext i; simp [carry]
  have e := a.sound h
  rw [hs, ht, hp, he] at e
  exact Path.finish e hu

/- Each cs entry is a vector of 28 carries packed in base 32,
with the first carry in the units place. -/
private def cs0 : ℕ := 0
private def cs1 : ℕ := 628050107383018408642641452472458230694944
private def cs2 : ℕ := 897817143519138416428153266875598401242144
private def cs3 : ℕ := 1077617955459943925898799614721604481812512
private def cs4 : ℕ := 1212501494925312236363414443023805295200288
private def cs5 : ℕ := 584451387542293827720772990551347064505344
private def cs6 : ℕ := 899178274284897622856933550564842847406112
private def cs7 : ℕ := 1077617956758018140533687113474947049162784
private def cs8 : ℕ := 449567848075657866655928779926144940016640
private def cs9 : ℕ := 403245538772226888764178514959953552244736
private def cs10 : ℕ := 987696967852895623449198797452201893626880
private def cs11 : ℕ := 404606709779553200183688126353895528104960
private def cs12 : ℕ := 404649246373532147415547801709956214850592
private def cs13 : ℕ := 987739503148800354838425744935109415470112
private def cs14 : ℕ := 449610424911165541566117271885355340039200
private def cs15 : ℕ := 449610426209239756201004770638697907389472
private def cs16 : ℕ := 1032656818460645824668962306699506923702304
private def cs17 : ℕ := 897774608182708441227253883010309512299520
private def cs18 : ℕ := 449567889615300385572558122356108406326272
private def cs19 : ℕ := 313323220640414613506480892458962447794176
private def cs20 : ℕ := 134883538167294095829727329548858246037504
private def cs21 : ℕ := 854217135987564882387840800085670603327520
private def cs22 : ℕ := 717972467013908384780810847415547875887136
private def cs23 : ℕ := 1032656818460645785983336041876676372662304
private def cs24 : ℕ := 314684351406173819935261176148206893958144
private def cs25 : ℕ := 134883539465368310464614828302200813387776
private def cs26 : ℕ := 852855964981466644965182168671857937548320
private def cs27 : ℕ := 717972425475533515293263999521763695330336
private def cs28 : ℕ := 1032656776922270916495789193982892192105504
private def cs29 : ℕ := 314726886742603756450497437696129386938368
private def cs30 : ℕ := 673011287218725979913617928528048259367936
private def cs31 : ℕ := 494571604745645076318122686737042490033152
private def cs32 : ℕ := 179843347236670626778579268546035144720384
private def cs33 : ℕ := 897773278954712656311417872726582130444320
private def cs34 : ℕ := 494529027911403851582603595608257419313152
private def cs35 : ℕ := 179800811940804271530607025311034254557184
private def cs36 : ℕ := 717929890179667160045291756286762805167136
private def cs37 : ℕ := 852813428387526075045724086440176291742720
private def cs38 : ℕ := 674373745914445171450228844649170522407936
private def cs39 : ℕ := 1032658147688641609584835174477770150479904
private def cs40 : ℕ := 314728215970599580051996570297223164755968
private def cs41 : ℕ := 358284400476122223463120490831918872429568
private def cs42 : ℕ := 538127747712792850241699759377954017149952
private def cs43 : ℕ := 852855963683392430293696329675177181905920
private def cs44 : ℕ := 358284358937747353975573642938134691872768
private def cs45 : ℕ := 538129078238862888514684730975728550609952
private def cs46 : ℕ := 179844676464666450380078401147128922537984
private def cs47 : ℕ := 1032656775624196701862082286885452481923104
private def cs48 : ℕ := 359645529943845591398232274351947357651968
private def cs49 : ℕ := 539490207706586256449796514495757035832352
private def cs50 : ℕ := 1032656775624196701824303354986211436463104
private def cs51 : ℕ := 674373747212519386121714683645851278050336
private def cs52 : ℕ := 897774608182708479912917005327675908261920
private def cs53 : ℕ := 314726886742603795136160560013495782900768
private def cs54 : ℕ := 134883539505933129671955062638242768617472
private def cs55 : ℕ := 942734458789192228577902628620665124653088
private def cs56 : ℕ := 1077617955418111456091229998062561215481888
private def cs57 : ℕ := 1077617955419379106691459380385562526582816
private def cs58 : ℕ := 717972467013908383571884991736936235336704
private def cs59 : ℕ := 807852248551780088947866641313849080349696
private def cs60 : ℕ := 179844676464666411694452136324298371497984
private def cs61 : ℕ := 269767036136120007785511814403140170547200
private def cs62 : ℕ := 134883496628919227513327369441896090828800
private def cs63 : ℕ := 807894785145759036179726316669909767095328
private def cs64 : ℕ := 178439682473120517676753562910104201756672
private def cs65 : ℕ := 809255956153085347599235928063851742955552
private def cs66 : ℕ := 224761991776511881524988698088695879730176
private def cs67 : ℕ := 762933605310011850790856320667696888874016
private def cs68 : ℕ := 359688066537786161317690356583629003457568
private def cs69 : ℕ := 719333596522156957841967686657985078166560
private def cs70 : ℕ := 764294776357904180708718682369604189227040
private def cs71 : ℕ := 224805856300412397830051655889382391414784
private def cs72 : ℕ := 449567889614032734972328740033107095225344
private def cs73 : ℕ := 762891070014146694797297171138449955161088
private def cs74 : ℕ := 179844719301115534501332156138352813277184

private def part0 : Walk :=
  (.edge cs0 cs1 8 5)

private def part1 : Walk :=
  (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8))

private def part2 : Walk :=
  (.edge cs3 cs4 9 9)

private def part3 : Walk :=
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.cat (.cat (.edge cs5 cs6 6 7)
  (.times (.cat (.cat (.edge cs6 cs7 8 8)
  (.edge cs7 cs4 8 9))
  (.cat (.edge cs4 cs1 7 4)
  (.edge cs1 cs6 6 7))) 50179272479215743748568954675529051479125535252258))
  (.cat (.edge cs6 cs7 8 8)
  (.cat (.edge cs7 cs4 8 9)
  (.edge cs4 cs5 1 4))))
  (.times (.cat (.cat (.edge cs5 cs6 6 7)
  (.edge cs6 cs7 8 8))
  (.cat (.edge cs7 cs4 8 9)
  (.edge cs4 cs5 1 4))) 23726342130328160915925408040678555479018847391871)))
  (.cat (.edge cs5 cs6 6 7)
  (.edge cs6 cs8 3 3)))

private def part4 : Walk :=
  (.edge cs8 cs9 1 3)

private def part5 : Walk :=
  (.times (.cat (.cat (.edge cs9 cs10 1 8)
  (.cat (.edge cs10 cs4 7 9)
  (.edge cs4 cs5 1 4)))
  (.cat (.edge cs5 cs6 6 7)
  (.cat (.edge cs6 cs8 3 3)
  (.edge cs8 cs9 1 3)))) 24400722885839190496134082379911639722759574808946)

private def part6 : Walk :=
  (.cat (.cat (.edge cs9 cs10 1 8)
  (.edge cs10 cs4 7 9))
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs6 6 7)))

private def part7 : Walk :=
  (.cat (.edge cs6 cs8 3 3)
  (.edge cs8 cs11 4 3))

private def part8 : Walk :=
  (.cat (.edge cs11 cs9 2 3)
  (.edge cs9 cs12 9 3))

private def part9 : Walk :=
  (.cat (.cat (.times (.cat (.cat (.edge cs12 cs13 2 8)
  (.cat (.edge cs13 cs4 8 9)
  (.edge cs4 cs1 7 4)))
  (.cat (.edge cs1 cs2 3 7)
  (.cat (.edge cs2 cs14 7 3)
  (.edge cs14 cs12 8 3)))) 5307361960909445125546158003665585073828048971838)
  (.times (.cat (.cat (.edge cs12 cs13 2 8)
  (.cat (.edge cs13 cs4 8 9)
  (.edge cs4 cs1 9 4)))
  (.cat (.edge cs1 cs6 6 7)
  (.cat (.edge cs6 cs15 8 3)
  (.edge cs15 cs12 7 3)))) 791275318869054532202467764868453409604400709922))
  (.cat (.times (.edge cs12 cs12 7 3) 66442271602499796398857168447763705013070542220506)
  (.cat (.times (.cat (.cat (.edge cs12 cs16 9 8)
  (.cat (.edge cs16 cs4 7 9)
  (.edge cs4 cs1 9 4)))
  (.cat (.edge cs1 cs6 6 7)
  (.cat (.edge cs6 cs15 8 3)
  (.edge cs15 cs12 7 3)))) 69368872288018748390035026399741412048706360539542)
  (.times (.edge cs12 cs12 8 3) 182880875353352174729372521299464517796980406260940))))

private def part10 : Walk :=
  (.edge cs12 cs11 4 3)

private def part11 : Walk :=
  .cat part9 part10

private def part12 : Walk :=
  .cat part8 part11

private def part13 : Walk :=
  (.times (.cat (.edge cs11 cs9 2 3)
  (.cat (.edge cs9 cs12 9 3)
  (.edge cs12 cs11 4 3))) 40005374503030941038188331640915068790424410470255)

private def part14 : Walk :=
  .cat part12 part13

private def part15 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs11 cs10 1 8)
  (.cat (.edge cs10 cs4 7 9)
  (.edge cs4 cs1 9 4)))
  (.cat (.edge cs1 cs6 6 7)
  (.cat (.edge cs6 cs8 3 3)
  (.edge cs8 cs11 4 3)))) 54769210441815564849398635300929164421270319961482)
  (.times (.cat (.cat (.edge cs11 cs10 1 8)
  (.cat (.edge cs10 cs4 7 9)
  (.edge cs4 cs1 9 4)))
  (.cat (.edge cs1 cs17 1 7)
  (.cat (.edge cs17 cs18 6 3)
  (.edge cs18 cs11 4 3)))) 43398273863752983893634885052489620585704612130051))

private def part16 : Walk :=
  .cat part14 part15

private def part17 : Walk :=
  (.edge cs11 cs9 2 3)

private def part18 : Walk :=
  .cat part16 part17

private def part19 : Walk :=
  .cat part7 part18

private def part20 : Walk :=
  .cat part6 part19

private def part21 : Walk :=
  (.times (.cat (.cat (.edge cs9 cs10 1 8)
  (.cat (.edge cs10 cs4 7 9)
  (.edge cs4 cs5 1 4)))
  (.cat (.cat (.edge cs5 cs6 6 7)
  (.edge cs6 cs8 3 3))
  (.cat (.edge cs8 cs11 4 3)
  (.edge cs11 cs9 2 3)))) 27996734373754661797151692885327721213081498693221)

private def part22 : Walk :=
  .cat part20 part21

private def part23 : Walk :=
  .cat part5 part22

private def part24 : Walk :=
  (.cat (.cat (.edge cs9 cs12 9 3)
  (.cat (.edge cs12 cs13 2 8)
  (.edge cs13 cs4 8 9)))
  (.cat (.edge cs4 cs1 7 4)
  (.cat (.edge cs1 cs19 4 2)
  (.edge cs19 cs20 2 1))))

private def part25 : Walk :=
  (.edge cs20 cs21 7 7)

private def part26 : Walk :=
  (.cat (.edge cs21 cs22 9 5)
  (.edge cs22 cs23 3 8))

private def part27 : Walk :=
  (.cat (.cat (.edge cs23 cs4 8 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs25 3 1)))

private def part28 : Walk :=
  (.edge cs25 cs26 4 7)

private def part29 : Walk :=
  (.edge cs26 cs27 8 5)

private def part30 : Walk :=
  (.edge cs27 cs28 2 8)

private def part31 : Walk :=
  (.edge cs28 cs29 1 2)

private def part32 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs29 cs12 9 3)
  (.edge cs12 cs13 2 8))
  (.cat (.edge cs13 cs4 7 9)
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2))))
  (.cat (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))
  (.cat (.edge cs26 cs30 1 5)
  (.cat (.edge cs30 cs23 4 8)
  (.edge cs23 cs29 1 2))))) 10971379507025847756531137801509338519863173857600)

private def part33 : Walk :=
  (.edge cs29 cs31 4 4)

private def part34 : Walk :=
  (.edge cs31 cs32 5 1)

private def part35 : Walk :=
  (.edge cs32 cs33 8 7)

private def part36 : Walk :=
  (.cat (.cat (.cat (.edge cs33 cs22 9 5)
  (.cat (.edge cs22 cs23 3 8)
  (.edge cs23 cs29 1 2)))
  (.cat (.edge cs29 cs34 1 4)
  (.cat (.edge cs34 cs35 4 1)
  (.times (.cat (.cat (.edge cs35 cs33 8 7)
  (.cat (.edge cs33 cs36 6 5)
  (.edge cs36 cs28 2 8)))
  (.cat (.edge cs28 cs29 1 2)
  (.cat (.edge cs29 cs34 1 4)
  (.edge cs34 cs35 4 1)))) 553055320900649558014380389845987139628022172142))))
  (.cat (.cat (.edge cs35 cs37 1 7)
  (.cat (.edge cs37 cs38 4 5)
  (.edge cs38 cs39 5 8)))
  (.cat (.cat (.edge cs39 cs40 2 2)
  (.edge cs40 cs31 4 4))
  (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs33 8 7)))))

private def part37 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs33 cs22 9 5)
  (.cat (.edge cs22 cs23 3 8)
  (.edge cs23 cs29 1 2)))
  (.cat (.edge cs29 cs34 1 4)
  (.cat (.edge cs34 cs35 4 1)
  (.edge cs35 cs37 1 7))))
  (.cat (.cat (.edge cs37 cs38 4 5)
  (.cat (.edge cs38 cs39 5 8)
  (.edge cs39 cs40 2 2)))
  (.cat (.edge cs40 cs31 4 4)
  (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs33 8 7))))) 44547380331386592077082649027533841147404747859301)

private def part38 : Walk :=
  .cat part36 part37

private def part39 : Walk :=
  (.edge cs33 cs22 9 5)

private def part40 : Walk :=
  .cat part38 part39

private def part41 : Walk :=
  .cat part35 part40

private def part42 : Walk :=
  (.cat (.cat (.edge cs22 cs23 3 8)
  (.edge cs23 cs41 5 2))
  (.cat (.edge cs41 cs42 5 4)
  (.edge cs42 cs32 5 1)))

private def part43 : Walk :=
  .cat part41 part42

private def part44 : Walk :=
  (.times (.cat (.cat (.edge cs32 cs33 8 7)
  (.cat (.edge cs33 cs22 9 5)
  (.edge cs22 cs23 3 8)))
  (.cat (.edge cs23 cs41 5 2)
  (.cat (.edge cs41 cs42 5 4)
  (.edge cs42 cs32 5 1)))) 16925628219430774209198639788752461806903258845241)

private def part45 : Walk :=
  .cat part43 part44

private def part46 : Walk :=
  (.times (.cat (.cat (.edge cs32 cs43 2 7)
  (.cat (.edge cs43 cs38 4 5)
  (.edge cs38 cs39 5 8)))
  (.cat (.edge cs39 cs40 2 2)
  (.cat (.edge cs40 cs31 4 4)
  (.edge cs31 cs32 5 1)))) 22459753338162479001869007767930373274317950672328)

private def part47 : Walk :=
  (.cat (.cat (.edge cs32 cs33 8 7)
  (.cat (.edge cs33 cs36 6 5)
  (.edge cs36 cs28 2 8)))
  (.cat (.cat (.edge cs28 cs44 4 2)
  (.times (.cat (.cat (.cat (.edge cs44 cs45 8 4)
  (.cat (.edge cs45 cs46 6 1)
  (.edge cs46 cs43 2 7)))
  (.cat (.edge cs43 cs38 4 5)
  (.cat (.edge cs38 cs39 5 8)
  (.edge cs39 cs40 2 2))))
  (.cat (.cat (.edge cs40 cs31 4 4)
  (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs33 8 7)))
  (.cat (.edge cs33 cs36 6 5)
  (.cat (.edge cs36 cs28 2 8)
  (.edge cs28 cs44 4 2))))) 45056339607456992070327427827881240712872447635530))
  (.cat (.edge cs44 cs42 5 4)
  (.edge cs42 cs32 5 1))))

private def part48 : Walk :=
  (.times (.cat (.cat (.edge cs32 cs33 8 7)
  (.cat (.edge cs33 cs36 6 5)
  (.edge cs36 cs28 2 8)))
  (.cat (.edge cs28 cs44 4 2)
  (.cat (.edge cs44 cs42 5 4)
  (.edge cs42 cs32 5 1)))) 58061403869265267573235393476424700117732921065613)

private def part49 : Walk :=
  .cat part47 part48

private def part50 : Walk :=
  .cat part46 part49

private def part51 : Walk :=
  .cat part45 part50

private def part52 : Walk :=
  .cat part34 part51

private def part53 : Walk :=
  (.cat (.edge cs32 cs33 8 7)
  (.cat (.edge cs33 cs36 6 5)
  (.edge cs36 cs28 2 8)))

private def part54 : Walk :=
  .cat part52 part53

private def part55 : Walk :=
  (.cat (.cat (.edge cs28 cs44 4 2)
  (.cat (.edge cs44 cs9 2 3)
  (.edge cs9 cs47 6 8)))
  (.cat (.times (.cat (.cat (.edge cs47 cs4 7 9)
  (.cat (.edge cs4 cs1 9 4)
  (.edge cs1 cs17 1 7)))
  (.cat (.edge cs17 cs18 6 3)
  (.cat (.edge cs18 cs11 4 3)
  (.edge cs11 cs47 6 8)))) 68546083155705198595103581384671807660271442445204)
  (.cat (.edge cs47 cs4 6 9)
  (.edge cs4 cs1 7 4))))

private def part56 : Walk :=
  .cat part54 part55

private def part57 : Walk :=
  (.cat (.cat (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8))
  (.cat (.edge cs3 cs48 6 2)
  (.cat (.times (.cat (.cat (.edge cs48 cs49 9 4)
  (.cat (.edge cs49 cs35 3 1)
  (.edge cs35 cs37 1 7)))
  (.cat (.edge cs37 cs38 4 5)
  (.cat (.edge cs38 cs50 1 8)
  (.edge cs50 cs48 7 2)))) 32511456477149209627849849433634200863201622862456)
  (.edge cs48 cs49 9 4))))
  (.cat (.cat (.edge cs49 cs35 3 1)
  (.cat (.edge cs35 cs37 1 7)
  (.edge cs37 cs38 4 5)))
  (.cat (.edge cs38 cs39 5 8)
  (.cat (.edge cs39 cs40 2 2)
  (.edge cs40 cs31 4 4)))))

private def part58 : Walk :=
  .cat part56 part57

private def part59 : Walk :=
  (.times (.cat (.cat (.cat (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs33 8 7))
  (.cat (.edge cs33 cs36 6 5)
  (.edge cs36 cs28 2 8)))
  (.cat (.cat (.edge cs28 cs44 4 2)
  (.edge cs44 cs9 2 3))
  (.cat (.edge cs9 cs47 6 8)
  (.cat (.edge cs47 cs4 6 9)
  (.edge cs4 cs1 7 4)))))
  (.cat (.cat (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8))
  (.cat (.edge cs3 cs48 6 2)
  (.cat (.edge cs48 cs49 9 4)
  (.edge cs49 cs35 3 1))))
  (.cat (.cat (.edge cs35 cs37 1 7)
  (.edge cs37 cs38 4 5))
  (.cat (.edge cs38 cs39 5 8)
  (.cat (.edge cs39 cs40 2 2)
  (.edge cs40 cs31 4 4)))))) 20521762611221464740768323915451551251223634689393)

private def part60 : Walk :=
  .cat part58 part59

private def part61 : Walk :=
  .cat part60 part34

private def part62 : Walk :=
  .cat part33 part61

private def part63 : Walk :=
  (.cat (.cat (.edge cs32 cs43 2 7)
  (.edge cs43 cs38 4 5))
  (.cat (.edge cs38 cs50 1 8)
  (.edge cs50 cs29 1 2)))

private def part64 : Walk :=
  .cat part62 part63

private def part65 : Walk :=
  .cat part32 part64

private def part66 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs29 cs31 4 4)
  (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs43 2 7)))
  (.cat (.edge cs43 cs38 4 5)
  (.cat (.edge cs38 cs50 1 8)
  (.edge cs50 cs29 1 2)))) 22123042450844185648730581529560976299616047260935)
  (.times (.cat (.cat (.edge cs29 cs34 1 4)
  (.cat (.edge cs34 cs35 4 1)
  (.edge cs35 cs37 1 7)))
  (.cat (.edge cs37 cs38 4 5)
  (.cat (.edge cs38 cs50 1 8)
  (.edge cs50 cs29 1 2)))) 16224322172169017414081122391900749760288499777828))

private def part67 : Walk :=
  .cat part65 part66

private def part68 : Walk :=
  .cat part67 part33

private def part69 : Walk :=
  .cat part31 part68

private def part70 : Walk :=
  (.cat (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs43 2 7))
  (.cat (.edge cs43 cs27 8 5)
  (.edge cs27 cs28 2 8)))

private def part71 : Walk :=
  .cat part69 part70

private def part72 : Walk :=
  (.times (.cat (.cat (.edge cs28 cs29 1 2)
  (.cat (.edge cs29 cs31 4 4)
  (.edge cs31 cs32 5 1)))
  (.cat (.edge cs32 cs43 2 7)
  (.cat (.edge cs43 cs27 8 5)
  (.edge cs27 cs28 2 8)))) 24232757655752694850391020468426021898624157624935)

private def part73 : Walk :=
  .cat part71 part72

private def part74 : Walk :=
  (.edge cs28 cs44 4 2)

private def part75 : Walk :=
  .cat part73 part74

private def part76 : Walk :=
  .cat part30 part75

private def part77 : Walk :=
  (.cat (.cat (.edge cs44 cs42 5 4)
  (.edge cs42 cs32 5 1))
  (.cat (.edge cs32 cs43 2 7)
  (.edge cs43 cs27 8 5)))

private def part78 : Walk :=
  .cat part76 part77

private def part79 : Walk :=
  (.times (.cat (.cat (.edge cs27 cs28 2 8)
  (.cat (.edge cs28 cs44 4 2)
  (.edge cs44 cs42 5 4)))
  (.cat (.edge cs42 cs32 5 1)
  (.cat (.edge cs32 cs43 2 7)
  (.edge cs43 cs27 8 5)))) 32544726034994672780748049881554702649895360204469)

private def part80 : Walk :=
  .cat part78 part79

private def part81 : Walk :=
  .cat part29 part80

private def part82 : Walk :=
  (.cat (.edge cs27 cs28 2 8)
  (.cat (.edge cs28 cs29 1 2)
  (.edge cs29 cs12 9 3)))

private def part83 : Walk :=
  .cat part81 part82

private def part84 : Walk :=
  (.cat (.cat (.edge cs12 cs13 2 8)
  (.cat (.edge cs13 cs4 7 9)
  (.edge cs4 cs5 1 4)))
  (.cat (.edge cs5 cs24 6 2)
  (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))))

private def part85 : Walk :=
  .cat part83 part84

private def part86 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs26 cs27 8 5)
  (.edge cs27 cs28 2 8))
  (.cat (.edge cs28 cs29 1 2)
  (.cat (.edge cs29 cs12 9 3)
  (.edge cs12 cs13 2 8))))
  (.cat (.cat (.edge cs13 cs4 7 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs24 6 2)
  (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))))) 10111727528709525268278183417327526873114291610171)
  (.times (.cat (.cat (.cat (.edge cs26 cs51 5 5)
  (.edge cs51 cs28 2 8))
  (.cat (.edge cs28 cs29 1 2)
  (.cat (.edge cs29 cs12 9 3)
  (.edge cs12 cs13 2 8))))
  (.cat (.cat (.edge cs13 cs4 7 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs24 6 2)
  (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))))) 14949778598244380939816938576891082965463089557828))

private def part87 : Walk :=
  .cat part85 part86

private def part88 : Walk :=
  .cat part28 part87

private def part89 : Walk :=
  (.cat (.edge cs26 cs30 1 5)
  (.edge cs30 cs23 4 8))

private def part90 : Walk :=
  .cat part88 part89

private def part91 : Walk :=
  .cat part27 part90

private def part92 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs23 cs4 8 9)
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2)))
  (.cat (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))
  (.cat (.edge cs26 cs30 1 5)
  (.edge cs30 cs23 4 8)))) 9677987583643497275640178416259711653881981932163)
  (.times (.cat (.cat (.edge cs23 cs41 5 2)
  (.cat (.edge cs41 cs45 8 4)
  (.edge cs45 cs46 6 1)))
  (.cat (.edge cs46 cs52 9 7)
  (.cat (.edge cs52 cs22 9 5)
  (.edge cs22 cs23 3 8)))) 151170697369184404666155338714687660634220336178244))

private def part93 : Walk :=
  .cat part91 part92

private def part94 : Walk :=
  (.edge cs23 cs4 8 9)

private def part95 : Walk :=
  .cat part93 part94

private def part96 : Walk :=
  .cat part26 part95

private def part97 : Walk :=
  (.cat (.cat (.edge cs4 cs1 9 4)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.edge cs20 cs21 7 7)))

private def part98 : Walk :=
  .cat part96 part97

private def part99 : Walk :=
  (.times (.cat (.cat (.edge cs21 cs22 9 5)
  (.cat (.edge cs22 cs23 3 8)
  (.edge cs23 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs1 9 4)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.edge cs20 cs21 7 7)))) 60748276742976954334306738188347304611726435482925)

private def part100 : Walk :=
  .cat part98 part99

private def part101 : Walk :=
  (.edge cs21 cs51 5 5)

private def part102 : Walk :=
  .cat part100 part101

private def part103 : Walk :=
  .cat part25 part102

private def part104 : Walk :=
  (.cat (.edge cs51 cs28 2 8)
  (.cat (.edge cs28 cs44 4 2)
  (.edge cs44 cs9 2 3)))

private def part105 : Walk :=
  .cat part103 part104

private def part106 : Walk :=
  .cat part24 part105

private def part107 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs9 cs12 9 3)
  (.edge cs12 cs13 2 8))
  (.cat (.edge cs13 cs4 8 9)
  (.cat (.edge cs4 cs1 7 4)
  (.edge cs1 cs19 4 2))))
  (.cat (.cat (.edge cs19 cs20 2 1)
  (.cat (.edge cs20 cs21 7 7)
  (.edge cs21 cs51 5 5)))
  (.cat (.edge cs51 cs28 2 8)
  (.cat (.edge cs28 cs44 4 2)
  (.edge cs44 cs9 2 3))))) 21576623706289855367536248039229744618308440672489)

private def part108 : Walk :=
  .cat part106 part107

private def part109 : Walk :=
  (.cat (.times (.edge cs9 cs9 3 3) 175478123931677367783083830473401481717425116473296)
  (.times (.edge cs9 cs9 2 3) 301373551649784165315464519589409535689658659621454))

private def part110 : Walk :=
  .cat part108 part109

private def part111 : Walk :=
  .cat part23 part110

private def part112 : Walk :=
  .cat part4 part111

private def part113 : Walk :=
  (.cat (.edge cs9 cs10 1 8)
  (.edge cs10 cs4 9 9))

private def part114 : Walk :=
  .cat part112 part113

private def part115 : Walk :=
  .cat part3 part114

private def part116 : Walk :=
  (.times (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs6 6 7)
  (.edge cs6 cs8 3 3)))
  (.cat (.edge cs8 cs9 1 3)
  (.cat (.edge cs9 cs10 1 8)
  (.edge cs10 cs4 9 9)))) 8891134327534073315077053376993844045642797889183)

private def part117 : Walk :=
  .cat part115 part116

private def part118 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs53 9 2)
  (.edge cs53 cs54 4 1)))
  (.cat (.cat (.edge cs54 cs37 1 7)
  (.edge cs37 cs38 4 5))
  (.cat (.edge cs38 cs50 1 8)
  (.edge cs50 cs4 9 9)))) 17191420692717601763192779547685092730942271980042)
  (.times (.cat (.cat (.edge cs4 cs1 7 4)
  (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs14 7 3)))
  (.cat (.edge cs14 cs12 8 3)
  (.cat (.edge cs12 cs13 2 8)
  (.edge cs13 cs4 7 9)))) 30959618698342266526055518453645702563729418893270))

private def part119 : Walk :=
  .cat part117 part118

private def part120 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs25 3 1)))
  (.cat (.edge cs25 cs26 4 7)
  (.cat (.edge cs26 cs30 1 5)
  (.edge cs30 cs23 4 8))))
  (.cat (.cat (.edge cs23 cs41 5 2)
  (.cat (.edge cs41 cs45 8 4)
  (.edge cs45 cs46 6 1)))
  (.cat (.cat (.edge cs46 cs43 2 7)
  (.edge cs43 cs38 4 5))
  (.cat (.edge cs38 cs39 5 8)
  (.edge cs39 cs4 8 9))))) 1581891108070221970562568035644979248693029175560)
  (.times (.cat (.cat (.edge cs4 cs1 7 4)
  (.cat (.edge cs1 cs6 6 7)
  (.edge cs6 cs15 8 3)))
  (.cat (.edge cs15 cs12 7 3)
  (.cat (.edge cs12 cs13 2 8)
  (.edge cs13 cs4 9 9)))) 46176864005950435691520649045109926100174400954438))

private def part121 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs4 cs1 7 4)
  (.edge cs1 cs2 3 7))
  (.cat (.edge cs2 cs3 7 8)
  (.cat (.edge cs3 cs48 6 2)
  (.edge cs48 cs49 9 4))))
  (.cat (.cat (.edge cs49 cs35 3 1)
  (.edge cs35 cs37 1 7))
  (.cat (.edge cs37 cs38 4 5)
  (.cat (.edge cs38 cs39 5 8)
  (.edge cs39 cs4 8 9))))) 49933571759149508750798600071629579454411422873714)
  (.cat (.times (.cat (.cat (.edge cs4 cs1 7 4)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs56 4 8)
  (.edge cs56 cs4 8 9))) 20936936406543417052196986747224107505796015091867)
  (.times (.cat (.cat (.edge cs4 cs1 9 4)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs56 4 8)
  (.edge cs56 cs4 8 9))) 46939495652366299411469988192810365524562111128699)))

private def part122 : Walk :=
  .cat part120 part121

private def part123 : Walk :=
  .cat part119 part122

private def part124 : Walk :=
  .cat part2 part123

private def part125 : Walk :=
  (.cat (.edge cs4 cs1 7 4)
  (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8)))

private def part126 : Walk :=
  .cat part124 part125

private def part127 : Walk :=
  (.times (.cat (.cat (.edge cs3 cs4 9 9)
  (.edge cs4 cs1 7 4))
  (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8))) 13877379061441786019728616464669739329020835205963)

private def part128 : Walk :=
  .cat part126 part127

private def part129 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs3 cs4 5 9)
  (.edge cs4 cs1 7 4))
  (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8))) 24524326308738070758764415263251841797746269848764)
  (.times (.cat (.cat (.edge cs3 cs4 8 9)
  (.edge cs4 cs1 7 4))
  (.cat (.edge cs1 cs2 3 7)
  (.edge cs2 cs3 7 8))) 33302361259221851784306927748089570050516025872130))

private def part130 : Walk :=
  .cat part128 part129

private def part131 : Walk :=
  (.edge cs3 cs48 6 2)

private def part132 : Walk :=
  .cat part130 part131

private def part133 : Walk :=
  .cat part1 part132

private def part134 : Walk :=
  (.cat (.cat (.edge cs48 cs11 5 3)
  (.edge cs11 cs10 1 8))
  (.cat (.edge cs10 cs4 7 9)
  (.edge cs4 cs1 7 4)))

private def part135 : Walk :=
  .cat part133 part134

private def part136 : Walk :=
  (.times (.cat (.cat (.edge cs1 cs2 3 7)
  (.cat (.edge cs2 cs3 7 8)
  (.edge cs3 cs48 6 2)))
  (.cat (.cat (.edge cs48 cs11 5 3)
  (.edge cs11 cs10 1 8))
  (.cat (.edge cs10 cs4 7 9)
  (.edge cs4 cs1 7 4)))) 24753706663374239207867830378011937257787849915706)

private def part137 : Walk :=
  .cat part135 part136

private def part138 : Walk :=
  .cat part0 part137

private def part139 : Walk :=
  (.cat (.edge cs1 cs17 1 7)
  (.cat (.edge cs17 cs57 6 8)
  (.cat (.times (.cat (.cat (.edge cs57 cs4 9 9)
  (.edge cs4 cs1 7 4))
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs57 6 8))) 265810367051933140034105246609531068494630170880)
  (.times (.cat (.cat (.edge cs57 cs4 7 9)
  (.edge cs4 cs1 7 4))
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs57 6 8))) 4598658327009159627137910140027566122542528203854))))

private def part140 : Walk :=
  .cat part138 part139

private def part141 : Walk :=
  (.cat (.cat (.edge cs57 cs4 7 9)
  (.cat (.edge cs4 cs58 3 5)
  (.edge cs58 cs59 3 6)))
  (.cat (.times (.edge cs59 cs59 2 6) 6817795078873954176855887012570029805326984070036)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 3 0))))

private def part142 : Walk :=
  .cat part140 part141

private def part143 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs57 6 8)
  (.edge cs57 cs4 7 9)))
  (.cat (.cat (.edge cs4 cs58 3 5)
  (.edge cs58 cs59 3 6))
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 3 0)))) 323607928480792861256551290799915695904510701473)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs53 8 2))
  (.cat (.edge cs53 cs54 4 1)
  (.edge cs54 cs0 6 0))) 2165888994170451048655197361001194886867606080188))

private def part144 : Walk :=
  .cat part142 part143

private def part145 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs57 6 8)))
  (.cat (.cat (.edge cs57 cs5 4 4)
  (.edge cs5 cs61 2 2))
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 3 0)))) 3514093903681727265623303391232002976122698514600)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.edge cs20 cs0 5 0))) 3983225732016761609813451944398562633452681527756))

private def part146 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs56 4 8)
  (.cat (.edge cs56 cs5 4 4)
  (.edge cs5 cs24 6 2))))
  (.cat (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))
  (.cat (.edge cs26 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 3 0))))) 5007386626095817388305437652214780675249572535814)
  (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs64 7 1)
  (.cat (.times (.cat (.edge cs64 cs1 6 5)
  (.cat (.edge cs1 cs19 4 2)
  (.edge cs19 cs64 7 1))) 24302974905249215185924614818882875796441954992992)
  (.edge cs64 cs0 4 0)))))

private def part147 : Walk :=
  .cat part145 part146

private def part148 : Walk :=
  .cat part144 part147

private def part149 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs64 7 1)
  (.edge cs64 cs0 4 0))) 7763028427074340464200701218030660284792852563961)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs56 4 8)
  (.cat (.edge cs56 cs5 4 4)
  (.edge cs5 cs24 6 2))))
  (.cat (.cat (.edge cs24 cs25 3 1)
  (.cat (.edge cs25 cs26 4 7)
  (.edge cs26 cs27 8 5)))
  (.cat (.edge cs27 cs63 6 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 3 0))))) 8119025901494344534748902573003421083949720841246))

private def part150 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs55 9 7)
  (.edge cs55 cs56 4 8)))
  (.cat (.cat (.edge cs56 cs5 4 4)
  (.edge cs5 cs61 2 2))
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 3 0)))) 110304681645654209635815067177925819581781920680)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.cat (.edge cs20 cs21 7 7)
  (.edge cs21 cs51 5 5))))
  (.cat (.cat (.edge cs51 cs28 2 8)
  (.edge cs28 cs29 1 2))
  (.cat (.edge cs29 cs31 4 4)
  (.cat (.edge cs31 cs32 5 1)
  (.edge cs32 cs0 2 0))))) 8373930955555664240960623496791474279546038491406))

private def part151 : Walk :=
  .cat part149 part150

private def part152 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs6 6 7))
  (.cat (.edge cs6 cs65 7 6)
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 2 0)))) 11383845282533915550070412416089291104988422549268)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 8 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 6 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 3 0)))) 12341493529213279676081608552172715313428341503644))

private def part153 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs59 1 6)
  (.cat (.edge cs59 cs66 8 1)
  (.edge cs66 cs0 2 0)))) 13680879349350797305651084806552944448132381042982)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs59 1 6)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 3 0)))) 7368878854467087886370499573935265178147857363278))

private def part154 : Walk :=
  .cat part152 part153

private def part155 : Walk :=
  .cat part151 part154

private def part156 : Walk :=
  .cat part148 part155

private def part157 : Walk :=
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 8 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.cat (.edge cs67 cs63 5 6)
  (.edge cs63 cs65 8 6))
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 2 0)))) 13832322466343428013046525225470343784814713561466)

private def part158 : Walk :=
  (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs57 6 8)
  (.cat (.edge cs57 cs68 9 2)
  (.times (.cat (.cat (.edge cs68 cs12 9 3)
  (.cat (.edge cs12 cs13 2 8)
  (.edge cs13 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs1 9 4)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs57 6 8)
  (.edge cs57 cs68 9 2)))) 63870548292724302521076703633146819905611264283628))))
  (.cat (.cat (.edge cs68 cs49 9 4)
  (.cat (.edge cs49 cs35 3 1)
  (.edge cs35 cs33 8 7)))
  (.cat (.edge cs33 cs65 7 6)
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 2 0)))))

private def part159 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs57 6 8)
  (.cat (.edge cs57 cs68 9 2)
  (.edge cs68 cs49 9 4))))
  (.cat (.cat (.edge cs49 cs35 3 1)
  (.edge cs35 cs33 8 7))
  (.cat (.edge cs33 cs65 7 6)
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 2 0))))) 15167581679327792992973789335635278680459987415609)

private def part160 : Walk :=
  .cat part158 part159

private def part161 : Walk :=
  .cat part157 part160

private def part162 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 8 2)
  (.edge cs53 cs54 4 1)))
  (.cat (.cat (.edge cs54 cs37 1 7)
  (.edge cs37 cs59 1 6))
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 3 0)))) 12173283105520344831975637483573483240528302386574)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs57 6 8)
  (.edge cs57 cs4 7 9)))
  (.cat (.cat (.edge cs4 cs69 5 5)
  (.edge cs69 cs65 9 6))
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 2 0)))) 26770484629560040488691867497146574025820219743332))

private def part163 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 8 2)
  (.edge cs53 cs70 9 6)))
  (.cat (.edge cs70 cs65 8 6)
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 2 0)))) 496496389253160847455151421836466944060183039404)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs2 3 7))
  (.cat (.edge cs2 cs3 7 8)
  (.edge cs3 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs69 5 5)
  (.edge cs69 cs63 6 6))
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 3 0)))) 31361816505383544522156074676677534457053975944212))

private def part164 : Walk :=
  .cat part162 part163

private def part165 : Walk :=
  .cat part161 part164

private def part166 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs57 6 8)
  (.cat (.edge cs57 cs68 9 2)
  (.edge cs68 cs49 9 4))))
  (.cat (.cat (.edge cs49 cs35 3 1)
  (.edge cs35 cs37 1 7))
  (.cat (.edge cs37 cs59 1 6)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 3 0))))) 34315629573903343783113881886403926172012112889690)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 8 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 3 0)))) 23089408013009113718184751803062310882114236719576))

private def part167 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs61 1 2))
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 3 0))) 34514176394264793766812646884069217215100123809162)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs64 7 1)
  (.edge cs64 cs0 5 0))) 34790095504245403226667853474331501037478029537084))

private def part168 : Walk :=
  .cat part166 part167

private def part169 : Walk :=
  (.cat (.times (.cat (.edge cs0 cs71 3 2)
  (.edge cs71 cs0 2 0)) 34839523173726258265154518614455378138003195041332)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs6 6 7))
  (.cat (.edge cs6 cs7 8 8)
  (.edge cs7 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2))
  (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs0 5 0)))) 35205545430314291348993204547356532240848912183844))

private def part170 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs6 6 7))
  (.cat (.edge cs6 cs7 8 8)
  (.edge cs7 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs58 3 5)
  (.edge cs58 cs63 6 6))
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 4 0)))) 35288425738436566098360396386053191727057474760724)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs61 1 2))
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 5 0))) 37192624146798415801557709637443096131967117148862))

private def part171 : Walk :=
  .cat part169 part170

private def part172 : Walk :=
  .cat part168 part171

private def part173 : Walk :=
  .cat part165 part172

private def part174 : Walk :=
  .cat part156 part173

private def part175 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs2 3 7))
  (.cat (.edge cs2 cs3 7 8)
  (.cat (.edge cs3 cs48 6 2)
  (.edge cs48 cs49 9 4))))
  (.cat (.cat (.edge cs49 cs35 3 1)
  (.edge cs35 cs37 1 7))
  (.cat (.edge cs37 cs59 1 6)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 4 0))))) 26330184086964812765527477037526692856800056465566)
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs64 7 1)
  (.edge cs64 cs0 2 0))) 57237294522082241724880081460583270442271776169880)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.edge cs20 cs0 2 0))) 61665261685743069990765523349892752360378115398358)))

private def part176 : Walk :=
  (.times (.cat (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs56 4 8)
  (.edge cs56 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2))
  (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))))
  (.cat (.cat (.cat (.edge cs26 cs30 1 5)
  (.edge cs30 cs23 4 8))
  (.cat (.edge cs23 cs29 1 2)
  (.edge cs29 cs34 1 4)))
  (.cat (.cat (.edge cs34 cs35 4 1)
  (.edge cs35 cs37 1 7))
  (.cat (.edge cs37 cs59 1 6)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 4 0)))))) 63180358261712327886924640662081401296342981043454)

private def part177 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs56 4 8)
  (.edge cs56 cs4 8 9)))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs61 2 2))
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 5 0)))) 24457925865510787042519335063514565472936323468538)

private def part178 : Walk :=
  .cat part176 part177

private def part179 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs18 6 3)
  (.cat (.edge cs18 cs11 4 3)
  (.edge cs11 cs47 6 8))))
  (.cat (.cat (.edge cs47 cs4 6 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs61 2 2)
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 5 0))))) 75075858658555551308936359452163487800851240960159)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs18 6 3)
  (.cat (.edge cs18 cs11 5 3)
  (.edge cs11 cs47 6 8))))
  (.cat (.cat (.edge cs47 cs4 6 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs61 2 2)
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 5 0))))) 8393078609167686431408464247329807585058872871541))

private def part180 : Walk :=
  .cat part178 part179

private def part181 : Walk :=
  .cat part175 part180

private def part182 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs17 1 7))
  (.cat (.edge cs17 cs18 6 3)
  (.cat (.edge cs18 cs11 5 3)
  (.edge cs11 cs47 6 8))))
  (.cat (.cat (.edge cs47 cs4 8 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs61 2 2)
  (.cat (.edge cs61 cs62 1 1)
  (.edge cs62 cs0 5 0))))) 35281964261414211222405330242352589437248022756006)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs55 9 7))
  (.cat (.edge cs55 cs72 4 3)
  (.cat (.edge cs72 cs11 4 3)
  (.edge cs11 cs47 6 8))))
  (.cat (.cat (.edge cs47 cs4 8 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs53 9 2)
  (.cat (.edge cs53 cs54 4 1)
  (.edge cs54 cs0 5 0))))) 83413543035615599864281603353772201319185015243080))

private def part183 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.edge cs1 cs53 8 2))
  (.cat (.edge cs53 cs54 4 1)
  (.edge cs54 cs0 5 0))) 50525191022752753228305318288445298612301357031164)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs18 6 3)))
  (.cat (.edge cs18 cs11 5 3)
  (.cat (.edge cs11 cs47 6 8)
  (.edge cs47 cs4 8 9))))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs73 3 6)))
  (.cat (.edge cs73 cs59 2 6)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 4 0))))) 55637731031644540440331967442781369053374129800188))

private def part184 : Walk :=
  .cat part182 part183

private def part185 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 8 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 4 0)))) 58912492063826560104525207011935056984764884320447)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 9 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 4 0)))) 13997168612747895250154150996034501393589094708247))

private def part186 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs57 6 8)))
  (.cat (.edge cs57 cs68 9 2)
  (.cat (.edge cs68 cs12 8 3)
  (.edge cs12 cs16 9 8))))
  (.cat (.cat (.edge cs16 cs4 7 9)
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2)))
  (.cat (.cat (.edge cs24 cs73 3 6)
  (.edge cs73 cs59 2 6))
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 5 0))))) 87408854676381004198351544632126610822966610460716)

private def part187 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs18 6 3)))
  (.cat (.edge cs18 cs11 5 3)
  (.cat (.edge cs11 cs47 6 8)
  (.edge cs47 cs4 9 9))))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs73 3 6)))
  (.cat (.edge cs73 cs59 2 6)
  (.cat (.edge cs59 cs60 1 1)
  (.edge cs60 cs0 5 0))))) 24245896442548473738114630510662558845792540403148)

private def part188 : Walk :=
  .cat part186 part187

private def part189 : Walk :=
  .cat part185 part188

private def part190 : Walk :=
  .cat part184 part189

private def part191 : Walk :=
  .cat part181 part190

private def part192 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs18 6 3)))
  (.cat (.edge cs18 cs11 5 3)
  (.cat (.edge cs11 cs16 9 8)
  (.edge cs16 cs4 7 9))))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs53 9 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 5 0))))) 44542069913366488956161561146599264834075151810512)

private def part193 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs18 6 3)))
  (.cat (.edge cs18 cs11 5 3)
  (.cat (.edge cs11 cs47 6 8)
  (.edge cs47 cs4 9 9))))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs53 9 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 5 0))))) 25762839566238684009965406168058451647088246454285)

private def part194 : Walk :=
  .cat part192 part193

private def part195 : Walk :=
  (.cat (.times (.cat (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs2 4 7)
  (.edge cs2 cs3 7 8)))
  (.cat (.edge cs3 cs48 6 2)
  (.cat (.edge cs48 cs11 5 3)
  (.edge cs11 cs47 6 8))))
  (.cat (.cat (.edge cs47 cs4 9 9)
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs53 9 2)))
  (.cat (.cat (.edge cs53 cs67 4 6)
  (.edge cs67 cs63 5 6))
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 5 0))))) 56354654604250486700583364354454184421854778565187)
  (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 9 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs60 1 1)
  (.edge cs60 cs0 5 0)))) 8468507517007201566150714483164587023359009036286))

private def part196 : Walk :=
  .cat part194 part195

private def part197 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 8 5)
  (.cat (.edge cs1 cs53 9 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 2 0)))) 32611470825273323231006576892188025121437563801885)
  (.times (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs53 9 2)
  (.edge cs53 cs67 4 6)))
  (.cat (.edge cs67 cs63 5 6)
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 2 0)))) 50696129178264291601181495726178652550200218109513))

private def part198 : Walk :=
  (.cat (.times (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs53 9 2)
  (.edge cs53 cs70 9 6)))
  (.cat (.edge cs70 cs65 8 6)
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 3 0)))) 53887020025169411764365543168026413278691678486662)
  (.times (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs2 4 7)
  (.edge cs2 cs3 7 8)))
  (.cat (.cat (.edge cs3 cs48 6 2)
  (.edge cs48 cs11 5 3))
  (.cat (.edge cs11 cs16 9 8)
  (.edge cs16 cs4 8 9))))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs25 3 1)))
  (.cat (.cat (.edge cs25 cs26 4 7)
  (.edge cs26 cs63 4 6))
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 2 0))))) 72600473505551789594064126281332651051847042322300))

private def part199 : Walk :=
  .cat part197 part198

private def part200 : Walk :=
  .cat part196 part199

private def part201 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs2 4 7)
  (.edge cs2 cs3 7 8)))
  (.cat (.edge cs3 cs48 6 2)
  (.cat (.edge cs48 cs11 5 3)
  (.edge cs11 cs16 9 8))))
  (.cat (.cat (.edge cs16 cs4 8 9)
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs53 9 2)))
  (.cat (.cat (.edge cs53 cs70 9 6)
  (.edge cs70 cs65 8 6))
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 3 0))))) 29077205423811282667704328887191474330576575200432)

private def part202 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs2 4 7)
  (.edge cs2 cs3 7 8)))
  (.cat (.edge cs3 cs48 6 2)
  (.cat (.edge cs48 cs11 5 3)
  (.edge cs11 cs16 9 8))))
  (.cat (.cat (.edge cs16 cs4 9 9)
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs53 9 2)))
  (.cat (.cat (.edge cs53 cs70 9 6)
  (.edge cs70 cs65 8 6))
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 3 0))))) 50302856700221920294138524125702656911936656187036)

private def part203 : Walk :=
  .cat part201 part202

private def part204 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs2 4 7)
  (.edge cs2 cs3 7 8)))
  (.cat (.cat (.edge cs3 cs48 6 2)
  (.edge cs48 cs11 5 3))
  (.cat (.edge cs11 cs16 9 8)
  (.edge cs16 cs4 9 9))))
  (.cat (.cat (.edge cs4 cs5 1 4)
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs25 3 1)))
  (.cat (.cat (.edge cs25 cs26 4 7)
  (.edge cs26 cs63 4 6))
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 3 0))))) 9093300419914902467611191112895488525728501581946)

private def part205 : Walk :=
  (.times (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs19 4 2)
  (.edge cs19 cs20 2 1)))
  (.cat (.cat (.edge cs20 cs21 7 7)
  (.edge cs21 cs65 7 6))
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 3 0)))) 22481929123395117869748451143297099437939870767434)

private def part206 : Walk :=
  .cat part204 part205

private def part207 : Walk :=
  .cat part203 part206

private def part208 : Walk :=
  (.times (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs17 1 7)
  (.edge cs17 cs57 6 8)))
  (.cat (.cat (.edge cs57 cs68 9 2)
  (.edge cs68 cs12 8 3))
  (.cat (.edge cs12 cs11 4 3)
  (.edge cs11 cs16 9 8))))
  (.cat (.cat (.cat (.edge cs16 cs4 9 9)
  (.edge cs4 cs5 1 4))
  (.cat (.edge cs5 cs24 6 2)
  (.edge cs24 cs25 3 1)))
  (.cat (.cat (.edge cs25 cs26 4 7)
  (.edge cs26 cs63 4 6))
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 3 0))))) 97539746062482081025310864397932801320174222473018)

private def part209 : Walk :=
  (.times (.cat (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.edge cs20 cs21 7 7)))
  (.cat (.cat (.edge cs21 cs51 5 5)
  (.edge cs51 cs28 2 8))
  (.cat (.edge cs28 cs44 4 2)
  (.edge cs44 cs9 2 3))))
  (.cat (.cat (.cat (.edge cs9 cs47 6 8)
  (.edge cs47 cs4 9 9))
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2)))
  (.cat (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))
  (.cat (.edge cs26 cs63 4 6)
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 3 0)))))) 7909439294507604280596221068561981998895276684356)

private def part210 : Walk :=
  .cat part208 part209

private def part211 : Walk :=
  (.times (.cat (.cat (.cat (.cat (.edge cs0 cs1 9 5)
  (.edge cs1 cs19 4 2))
  (.cat (.edge cs19 cs20 2 1)
  (.edge cs20 cs21 7 7)))
  (.cat (.cat (.edge cs21 cs51 5 5)
  (.edge cs51 cs28 2 8))
  (.cat (.edge cs28 cs44 4 2)
  (.edge cs44 cs9 2 3))))
  (.cat (.cat (.cat (.edge cs9 cs47 6 8)
  (.edge cs47 cs4 9 9))
  (.cat (.edge cs4 cs5 1 4)
  (.edge cs5 cs24 6 2)))
  (.cat (.cat (.edge cs24 cs25 3 1)
  (.edge cs25 cs26 4 7))
  (.cat (.edge cs26 cs63 4 6)
  (.cat (.edge cs63 cs74 4 1)
  (.edge cs74 cs0 5 0)))))) 99293258175402746569038152394991188600240673483782)

private def part212 : Walk :=
  (.times (.cat (.cat (.edge cs0 cs1 9 5)
  (.cat (.edge cs1 cs19 4 2)
  (.edge cs19 cs20 2 1)))
  (.cat (.cat (.edge cs20 cs21 7 7)
  (.edge cs21 cs65 7 6))
  (.cat (.edge cs65 cs66 7 1)
  (.edge cs66 cs0 4 0)))) 136896635646593119176573887189997853245025625076084)

private def part213 : Walk :=
  .cat part211 part212

private def part214 : Walk :=
  .cat part210 part213

private def part215 : Walk :=
  .cat part207 part214

private def part216 : Walk :=
  .cat part200 part215

private def part217 : Walk :=
  .cat part191 part216

private def part218 : Walk :=
  .cat part174 part217

private def circuit : Walk := part218

private theorem checked : circuit.ok = true := by decide +kernel

private theorem uniform : ∀ i : ℕ, i < 28 → circuit.exps i = circuit.exps 0 := by
  decide +kernel

/-- There are 28 terms in arithmetic progression with a common positive
digit product. The common difference is free to differ from the product. -/
theorem twenty_eight :
    ∃ n p q : ℕ, 0 < n ∧ 0 < p ∧ 0 < q ∧
      ∀ i : ℕ, i < 28 → (Nat.digits 10 (n + i*p)).prod = q :=
  circuit.realize checked (by decide +kernel) (by decide +kernel) (by decide +kernel) uniform

end Tour
