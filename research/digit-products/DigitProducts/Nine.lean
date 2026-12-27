import Mathlib.Data.Nat.Digits.Lemmas

/-!
The decimal prefix and suffix transformation is due to Sehoon Kim,
*Decimal digit-product chains with unbounded steps*, section "Why the steps are unbounded".
https://github.com/sehoon-prolly/digit-product-chains

Valentin Strach used the transformation for runs up to seven terms.
https://github.com/ValentinStrach/digit-product-runs

Here it is proved directly from Mathlib's decimal digit definitions for any
run of a common width. The new input for the application is a nine-term run.
-/

namespace NineRun

/-- Prepend 25 and append 1 to a number of decimal width d. -/
def extend (d x : ℕ) : ℕ := 1 + 10 * (x + 10 ^ d * 25)

theorem digits_extend {d x : ℕ} (hx : (Nat.digits 10 x).length = d) :
    Nat.digits 10 (extend d x) = 1 :: (Nat.digits 10 x ++ [5, 2]) := by
  have h25 : Nat.digits 10 25 = [5, 2] := by decide +kernel
  rw [extend, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
  rw [← hx, ← Nat.digits_append_digits (by decide : 0 < 10), h25]

theorem extend_add (d n i p : ℕ) : extend d n + i * (10 * p) = extend d (n + i*p) := by
  unfold extend
  rw [Nat.mul_left_comm i 10 p, Nat.add_assoc 1, ← Nat.left_distrib,
      Nat.add_right_comm n (10 ^ d * 25) (i * p)]

theorem grow {L n p d : ℕ}
    (h : ∀ i : ℕ, i < L → (Nat.digits 10 (n + i*p)).length = d ∧
      (Nat.digits 10 (n + i*p)).prod = p) :
    ∀ i : ℕ, i < L → (Nat.digits 10 (extend d n + i * (10 * p))).length = d + 3 ∧
      (Nat.digits 10 (extend d n + i * (10 * p))).prod = 10 * p := by
  intro i hi
  obtain ⟨hw, hp⟩ := h i hi
  rw [extend_add, digits_extend hw]
  simp only [List.length_cons, List.length_append, hw, List.length_nil,
    List.prod_cons, List.prod_append, hp, List.prod_nil, one_mul, mul_one]
  constructor
  · trivial
  · exact Nat.mul_comm p 10

theorem unbounded_of_width {L n p d : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : ∀ i : ℕ, i < L → (Nat.digits 10 (n + i * p)).length = d ∧
      (Nat.digits 10 (n + i * p)).prod = p) (B : ℕ) :
    ∃ x q w : ℕ, B < x ∧ B < q ∧ ∀ i : ℕ, i < L →
      (Nat.digits 10 (x + i * q)).length = w ∧ (Nat.digits 10 (x + i * q)).prod = q := by
  induction B with
  | zero => exact ⟨n, p, d, hn, hp, h⟩
  | succ B ih =>
    obtain ⟨x, q, w, hx, hq, hw⟩ := ih
    refine ⟨extend w x, 10 * q, w + 3, ?_, ?_, grow hw⟩
    · unfold extend
      omega
    · omega

/-- Product of the first at most `2^h` digits, starting at the units place. -/
def lowProduct : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else n % 10
  | h + 1, n => lowProduct h n * lowProduct h (n / 10 ^ (2 ^ h))

theorem lowProduct_spec (h n : ℕ) :
    lowProduct h n * (Nat.digits 10 (n / 10 ^ (2 ^ h))).prod = (Nat.digits 10 n).prod := by
  induction h generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [lowProduct, hn]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.prod_cons]
      simp [lowProduct, hn]
  | succ h ih =>
    have hdiv : n / 10 ^ (2 ^ (h + 1)) = n / 10 ^ (2 ^ h) / 10 ^ (2 ^ h) := by
      rw [pow_succ, Nat.mul_two, pow_add, Nat.div_div_eq_div_mul]
    rw [lowProduct, hdiv, Nat.mul_assoc, ih, ih]

theorem lowProduct_eq (h n : ℕ) (hn : n < 10 ^ (2 ^ h)) :
    lowProduct h n = (Nat.digits 10 n).prod := by
  simpa [Nat.div_eq_of_lt hn] using lowProduct_spec h n

def start : ℕ := 7777777777777777777799999999999999999999999999999999999999999999999999999988888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888815975913816371495295686667445536371698998916447821831911921197655289412425532834973899551812889516572494898384949698681953472382213899399357416291915719868985572917998219919859657997533854675495383927489435915241869365631199165212374838258686277182474733454278977986112931177377371295937444984737145892142178152441112868811189125771658419996473998581115235424748834849155965126666835453251425312939153298473552634981957811276111188337467534527343213957679518269333345114727585273657781189975848988888888888888888888888888888888888888888888888888888888888

def step : ℕ := 9891942501600874489656151222015370144873476183911163987868389314034368737230020452459002012349825270723345071598987501333970591540759298627366490501975686187769909193338239284826928462972435745982986061963810496824595531074396075368357654637658802170527734277569985079798822292370419437067238377075490517540120418109815588046007980938175916472893772880376114404976712513962066664359504860964309798086078173020331591326921072722101415252288451302013928039015857444442109707276673153918794570137600000000000000000000000000000000000000000000000000000000000

private theorem certificate :
    0 < start ∧ 0 < step ∧ ∀ i : ℕ, i < 9 →
      start + i * step < 10 ^ (2 ^ 10) ∧ lowProduct 10 (start + i * step) = step := by
  decide +kernel

/-- Nine successive terms of the decimal digit-product iteration share a positive product. -/
theorem nine_terms :
    ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∀ i : ℕ, i < 9 → (Nat.digits 10 (n + i * p)).prod = p := by
  obtain ⟨hn, hp, checks⟩ := certificate
  refine ⟨start, step, hn, hp, ?_⟩
  intro i hi
  obtain ⟨bound, value⟩ := checks i hi
  exact (lowProduct_eq 10 _ bound).symm.trans value

/-- Every supplied term has exactly 769 decimal digits. -/
theorem seed_width (i : ℕ) (hi : i < 9) :
    (Nat.digits 10 (start + i * step)).length = 769 := by
  have h : ∀ j : ℕ, j < 9 →
      10 ^ 768 ≤ start + j * step ∧ start + j * step < 10 ^ 769 := by
    decide +kernel
  obtain ⟨lo, up⟩ := h i hi
  exact Nat.le_antisymm
    ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr up)
    (Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr lo))

/-- The start and common digit product of a nine-term run can be made
simultaneously larger than any prescribed bound. -/
theorem nine_terms_unbounded (B : ℕ) :
    ∃ n p : ℕ, B < n ∧ B < p ∧ ∀ i : ℕ, i < 9 →
      (Nat.digits 10 (n + i * p)).prod = p := by
  obtain ⟨hn, hp, checks⟩ := certificate
  have seed : ∀ i : ℕ, i < 9 → (Nat.digits 10 (start + i * step)).length = 769 ∧
      (Nat.digits 10 (start + i * step)).prod = step := by
    intro i hi
    obtain ⟨bound, value⟩ := checks i hi
    exact ⟨seed_width i hi, (lowProduct_eq 10 _ bound).symm.trans value⟩
  obtain ⟨x, q, w, hx, hq, hw⟩ := unbounded_of_width hn hp seed B
  exact ⟨x, q, hx, hq, fun i hi => (hw i hi).2⟩

end NineRun
