/- The functions of a rational that TypeTheory defines by its order, IntegerPart, FractionalPart, Round, Abs and Sign, and
its harmonic sums. Each lemma is one branch of a definition. -/
import Mathlib.Algebra.Order.Round
import Mathlib.Basic.Sign.Basic
import CountingFunctions

namespace TypeTheory

/-- The strict order, under a name of its own: y is x plus (n + 1) / (d + 1). -/
def rationalLess (x y : ℚ) : Prop := x < y
theorem ofPair_eq (x : ℤ) (d : ℕ) : RationalConversion.ofPair x d = (x : ℚ) / ((d + 1 : ℕ) : ℚ) := Rat.mkRat_eq_div x (d + 1)
theorem rationalLess_of (x y : ℚ) (n d : ℕ) (h : y = Rat.add x (RationalConversion.ofPair (Int.ofNat (n + 1)) d)) : rationalLess x y := by
  have h' : y = x + ((n + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by rw [h, ofPair_eq]; rfl
  have : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by positivity
  show x < y
  linarith
theorem rationalLess_to (x y : ℚ) (h : rationalLess x y) : ∃ n d : ℕ, y = Rat.add x (RationalConversion.ofPair (Int.ofNat (n + 1)) d) := by
  have h0 : 0 < y - x := sub_pos.mpr h
  have hn : 0 < (y - x).num := Rat.num_pos.mpr h0
  refine ⟨(y - x).num.toNat - 1, (y - x).den - 1, ?_⟩
  have e : Int.ofNat ((y - x).num.toNat - 1 + 1) = (y - x).num := by
    show (((y - x).num.toNat - 1 + 1 : ℕ) : ℤ) = _
    omega
  rw [e, RationalConversion.ofRat]
  show y = x + (y - x)
  ring

theorem rationalSub_eq (x y : ℚ) : Rat.sub x y = Rat.add x (Rat.neg y) := Rat.sub_eq_add_neg x y

/-- The integer between 0 and q nearest to q: the quotient of numerator and denominator that Lean truncates. -/
def truncate (q : ℚ) : ℤ := Int.tdiv q.num (q.den : ℤ)
theorem truncate_negative (q : ℚ) (h : rationalLess q (Rat.ofInt (Int.ofNat 0))) : ceiling q = truncate q := by
  have h : q < 0 := h
  have hn : 0 ≤ -q.num := by have := Rat.num_neg.mpr h; omega
  show ⌈q⌉ = _
  rw [truncate, ← neg_neg ⌈q⌉, ← Int.floor_neg, Rat.floor_def', Rat.num_neg_eq_neg_num, Rat.neg_den, ← Int.tdiv_eq_ediv_of_nonneg hn,
    Int.neg_tdiv, neg_neg]
theorem truncate_nonnegative (q : ℚ) (h : ¬ rationalLess q (Rat.ofInt (Int.ofNat 0))) : floor q = truncate q := by
  have h : 0 ≤ q := not_lt.mp h
  show ⌊q⌋ = _
  rw [truncate, Rat.floor_def', Int.tdiv_eq_ediv_of_nonneg (Rat.num_nonneg.mpr h)]
def fractional (q : ℚ) : ℚ := q - truncate q
theorem fractional_eq (q : ℚ) : Rat.sub q (Rat.ofInt (truncate q)) = fractional q := rfl

/-- Mathlib's round, which takes a half up, except that a half goes to the even neighbour. -/
def roundEven (q : ℚ) : ℤ := if Int.fract q = 1 / 2 ∧ ⌊q⌋ % 2 = 0 then ⌊q⌋ else round q
/-- Mathlib's round itself, for the check that the two are not taken for one another. -/
def roundUp (q : ℚ) : ℤ := round q
theorem round_differs : roundEven (1 / 2) = 0 ∧ roundUp (1 / 2) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [roundEven, ite_eq_left (by norm_num)]; norm_num
  · rw [roundUp, round]; norm_num
def half : ℚ := Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (Rat.ofInt (Int.ofNat 2)))
theorem half_eq : half = 1 / 2 := by show ((1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ)⁻¹ = _; norm_num
def excess (q : ℚ) : ℚ := Rat.sub q (Rat.ofInt (floor q))
theorem excess_eq (q : ℚ) : excess q = Int.fract q := rfl
theorem round_below (q : ℚ) (h : rationalLess (excess q) half) : floor q = roundEven q := by
  have h : Int.fract q < 1 / 2 := by have h : excess q < half := h; rwa [half_eq] at h
  show ⌊q⌋ = _
  rw [roundEven, ite_eq_right (by intro g; linarith [g.1]), round, ite_eq_left (by linarith)]
theorem ceil_of_fract (q : ℚ) (h : 0 < Int.fract q) : ⌈q⌉ = ⌊q⌋ + 1 := by
  rw [Int.ceil_eq_iff]; push_cast
  constructor <;> linarith [Int.self_sub_floor q, Int.lt_floor_add_one q]
theorem round_above (q : ℚ) (h : rationalLess half (excess q)) : Int.add (floor q) (Int.ofNat 1) = roundEven q := by
  have h : 1 / 2 < Int.fract q := by have h : half < excess q := h; rwa [half_eq] at h
  show ⌊q⌋ + 1 = _
  rw [roundEven, ite_eq_right (by intro g; linarith [g.1]), round, ite_eq_right (by linarith), ceil_of_fract q (by linarith)]
theorem fract_half (q : ℚ) (h1 : ¬ rationalLess (excess q) half) (h2 : ¬ rationalLess half (excess q)) : Int.fract q = 1 / 2 := by
  have h1 : half ≤ excess q := not_lt.mp h1
  have h2 : excess q ≤ half := not_lt.mp h2
  rw [half_eq] at h1 h2; exact le_antisymm h2 h1
theorem round_even (q : ℚ) (h1 : ¬ rationalLess (excess q) half) (h2 : ¬ rationalLess half (excess q))
    (h : Int.fmod (floor q) (Int.ofNat 2) = Int.ofNat 0) : floor q = roundEven q := by
  have he : ⌊q⌋ % 2 = 0 := by rw [← Int.fmod_eq_emod_of_nonneg _ (by norm_num)]; exact h
  show ⌊q⌋ = _
  rw [roundEven, ite_eq_left ⟨fract_half q h1 h2, he⟩]
theorem round_odd (q : ℚ) (h1 : ¬ rationalLess (excess q) half) (h2 : ¬ rationalLess half (excess q))
    (h : ¬ Int.fmod (floor q) (Int.ofNat 2) = Int.ofNat 0) : Int.add (floor q) (Int.ofNat 1) = roundEven q := by
  have he : ¬ ⌊q⌋ % 2 = 0 := fun e => h (by
    show Int.fmod ⌊q⌋ 2 = 0
    rw [Int.fmod_eq_emod_of_nonneg _ (by norm_num)]; exact e)
  have hf := fract_half q h1 h2
  show ⌊q⌋ + 1 = _
  rw [roundEven, ite_eq_right (fun g => he g.2), round, ite_eq_right (by rw [hf]; norm_num), ceil_of_fract q (by rw [hf]; norm_num)]

def rationalAbs (q : ℚ) : ℚ := |q|
theorem rationalAbs_negative (q : ℚ) (h : rationalLess q (Rat.ofInt (Int.ofNat 0))) : Rat.neg q = rationalAbs q := (abs_of_neg h).symm
theorem rationalAbs_nonnegative (q : ℚ) (h : ¬ rationalLess q (Rat.ofInt (Int.ofNat 0))) : q = rationalAbs q := (abs_of_nonneg (not_lt.mp h)).symm
/-- Mathlib's sign of a rational, as an integer. -/
def rationalSign (q : ℚ) : ℤ := (SignType.sign q : ℤ)
theorem rationalSign_negative (q : ℚ) (h : rationalLess q (Rat.ofInt (Int.ofNat 0))) : Int.neg (Int.ofNat 1) = rationalSign q := by
  rw [rationalSign, sign_neg h]; rfl
theorem rationalSign_zero (q : ℚ) (h : q = Rat.ofInt (Int.ofNat 0)) : Int.ofNat 0 = rationalSign q := by
  have h : q = 0 := h
  rw [rationalSign, h, _root_.sign_zero]; rfl
theorem rationalSign_positive (q : ℚ) (h : ¬ rationalLess q (Rat.ofInt (Int.ofNat 0))) (h0 : ¬ q = Rat.ofInt (Int.ofNat 0)) :
    Int.ofNat 1 = rationalSign q := by
  have : 0 < q := lt_of_le_of_ne (not_lt.mp h) (fun e => h0 e.symm)
  rw [rationalSign, sign_pos this]; rfl

/-- Powers, by the recursion TypeTheory has. -/
noncomputable def rationalPower (x : ℚ) (n : ℕ) : ℚ := Nat.rec (motive := fun _ => ℚ) (Rat.ofInt (Int.ofNat 1)) (fun _ v => Rat.mul v x) n
theorem rationalPower_zero (x : ℚ) : Rat.ofInt (Int.ofNat 1) = rationalPower x 0 := rfl
theorem rationalPower_succ (x : ℚ) (n : ℕ) : Rat.mul (rationalPower x n) x = rationalPower x (n + 1) := rfl
theorem rationalPower_eq (x : ℚ) (n : ℕ) : rationalPower x n = x ^ n := by
  induction n with
  | zero => exact (_root_.pow_zero x).symm
  | succ n ih => rw [← rationalPower_succ, ih, _root_.pow_succ]; rfl
theorem harmonic_term (n : ℕ) : Rat.add (harmonic n)
    (Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (Rat.add (Rat.ofInt (Int.ofNat n)) (Rat.ofInt (Int.ofNat 1))))) = harmonic (n + 1) := by
  rw [harmonic_succ]
  show harmonic n + ((1 : ℤ) : ℚ) * (((n : ℤ) : ℚ) + ((1 : ℤ) : ℚ))⁻¹ = _
  push_cast; ring
theorem harmonicOfOrder_zero (r : ℕ) : Rat.ofInt (Int.ofNat 0) = harmonicOfOrder 0 r := rfl
theorem harmonicOfOrder_term (n r : ℕ) : Rat.add (harmonicOfOrder n r)
    (Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (rationalPower (Rat.add (Rat.ofInt (Int.ofNat n)) (Rat.ofInt (Int.ofNat 1))) r))) =
    harmonicOfOrder (n + 1) r := by
  rw [rationalPower_eq, harmonicOfOrder, harmonicOfOrder, Finset.sum_range_succ]
  show _ + ((1 : ℤ) : ℚ) * ((((n : ℤ) : ℚ) + ((1 : ℤ) : ℚ)) ^ r)⁻¹ = _
  push_cast; ring

end TypeTheory
