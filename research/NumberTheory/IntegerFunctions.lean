/- TypeTheory's division of integers, transcribed on the parts of its normal pairs, and the functions made of it, proved to
be Lean's and Mathlib's. The image of x in Int has the parts (x.toNat, (-x).toNat). -/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import IntegerConversion
import NaturalFunctions

namespace TypeTheory

theorem toNat_ofPair (a b : ℕ) : Nat.sub a b = Int.toNat (IntegerConversion.ofPair a b) := by
  show a - b = _; unfold IntegerConversion.ofPair; omega
theorem toNat_neg_ofPair (a b : ℕ) : Nat.sub b a = Int.toNat (Int.neg (IntegerConversion.ofPair a b)) := by
  show b - a = Int.toNat (-_); unfold IntegerConversion.ofPair; omega

noncomputable def quotientOfParts (p q n : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) (Int.ofNat (quotient p n)) (fun j _ => Int.neg (Int.ofNat (quotient j n + 1))) q
noncomputable def integerQuotient (x₁ x₂ y₁ y₂ : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ)
    (Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun d _ => quotientOfParts x₂ x₁ (d + 1)) y₂)
    (fun c _ => quotientOfParts x₁ x₂ (c + 1)) y₁

theorem quotientOfParts_zero (p n : ℕ) : quotientOfParts p 0 n = Int.ofNat (p / n) := by rw [← quotient_eq]; rfl
theorem quotientOfParts_succ (p j n : ℕ) : quotientOfParts p (j + 1) n = Int.negSucc (j / n) := by rw [← quotient_eq]; rfl

theorem integerQuotient_eq (x y : ℤ) :
    integerQuotient (Int.toNat x) (Int.toNat (Int.neg x)) (Int.toNat y) (Int.toNat (Int.neg y)) = Int.fdiv x y := by
  rcases y with (_ | c) | d
  · exact (Int.fdiv_zero x).symm
  · rcases x with (_ | p) | j
    · exact (quotientOfParts_zero 0 (c + 1)).trans (by rw [Nat.zero_div]; rfl)
    · exact quotientOfParts_zero (p + 1) (c + 1)
    · exact quotientOfParts_succ 0 j (c + 1)
  · rcases x with (_ | p) | j
    · exact (quotientOfParts_zero 0 (d + 1)).trans (by rw [Nat.zero_div]; rfl)
    · exact quotientOfParts_succ 0 p (d + 1)
    · exact quotientOfParts_zero (j + 1) (d + 1)

theorem integerMod_eq (x y : ℤ) : Int.sub x (Int.mul y (Int.fdiv x y)) = Int.fmod x y := (Int.fmod_def x y).symm
theorem integerDivisible_of (x y : ℤ) (h : Int.fmod x y = Int.ofNat 0) : y ∣ x := Int.dvd_of_fmod_eq_zero h
theorem integerDivisible_to (x y : ℤ) (h : y ∣ x) : Int.fmod x y = Int.ofNat 0 := Int.fmod_eq_zero_of_dvd h
/-- Mathlib's `Even` and `Odd` at Lean's integers, under a name with no type class argument. -/
def Even (x : ℤ) : Prop := _root_.Even x
def Odd (x : ℤ) : Prop := _root_.Odd x
theorem even_of (x : ℤ) (h : Int.fmod x (Int.ofNat 2) = Int.ofNat 0) : Even x := even_iff_two_dvd.mpr (Int.dvd_of_fmod_eq_zero h)
theorem even_to (x : ℤ) (h : Even x) : Int.fmod x (Int.ofNat 2) = Int.ofNat 0 := Int.fmod_eq_zero_of_dvd (even_iff_two_dvd.mp h)
theorem odd_of (x : ℤ) (h : Int.fmod x (Int.ofNat 2) = Int.ofNat 1) : Odd x := by
  rw [Int.fmod_eq_emod_of_nonneg x (by decide)] at h; exact Int.odd_iff.mpr h
theorem odd_to (x : ℤ) (h : Odd x) : Int.fmod x (Int.ofNat 2) = Int.ofNat 1 := by
  rw [Int.fmod_eq_emod_of_nonneg x (by decide)]; exact Int.odd_iff.mp h
theorem natAbs_eq (x : ℤ) : Nat.add (Int.toNat x) (Int.toNat (Int.neg x)) = Int.natAbs x := by
  show Int.toNat x + Int.toNat (-x) = _; omega
theorem integerGCD_eq (x y : ℤ) : Nat.gcd (Int.natAbs x) (Int.natAbs y) = Int.gcd x y := rfl
theorem pow_succ (x : ℤ) (n : ℕ) : Int.pow x (n + 1) = Int.mul (Int.pow x n) x := Int.pow_succ x n
theorem pow_zero (x : ℤ) : Int.pow x 0 = Int.ofNat 1 := Int.pow_zero x
theorem integerLCM_eq (x y : ℤ) : Nat.lcm (Int.natAbs x) (Int.natAbs y) = Int.lcm x y := rfl
def integerPrime (x : ℤ) : Prop := _root_.Prime x
def integerCoprime (x y : ℤ) : Prop := IsCoprime x y
theorem integerPrime_iff (x : ℤ) : Nat.Prime (Int.natAbs x) ↔ integerPrime x := Int.prime_iff_natAbs_prime.symm
theorem integerCoprime_iff (x y : ℤ) : Nat.Coprime (Int.natAbs x) (Int.natAbs y) ↔ integerCoprime x y :=
  Int.isCoprime_iff_gcd_eq_one.symm

/-- The strict order, and the absolute value as an integer. -/
def less (x y : ℤ) : Prop := x < y
def abs (x : ℤ) : ℤ := |x|
theorem less_of (x y : ℤ) (h : Int.le (Int.add x (Int.ofNat 1)) y) : less x y := h
theorem less_to (x y : ℤ) (h : less x y) : Int.le (Int.add x (Int.ofNat 1)) y := h
theorem abs_negative (x : ℤ) (h : less x (Int.ofNat 0)) : Int.neg x = abs x := (abs_of_neg h).symm
theorem abs_nonnegative (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : x = abs x := (abs_of_nonneg (not_lt.mp h)).symm
theorem sign_negative (x : ℤ) (h : less x (Int.ofNat 0)) : Int.neg (Int.ofNat 1) = Int.sign x := (Int.sign_eq_neg_one_of_neg h).symm
theorem sign_zero (x : ℤ) (h : x = Int.ofNat 0) : Int.ofNat 0 = Int.sign x := by subst h; rfl
theorem sign_positive (x : ℤ) (h : ¬ less x (Int.ofNat 0)) (h0 : ¬ x = Int.ofNat 0) : Int.ofNat 1 = Int.sign x :=
  (Int.sign_eq_one_of_pos (lt_of_le_of_ne (not_lt.mp h) (Ne.symm h0))).symm

theorem toNat_negative (x : ℤ) (h : less x (Int.ofNat 0)) : 0 = Int.toNat x := (Int.toNat_of_nonpos (le_of_lt h)).symm
theorem toNat_nonnegative (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : Int.natAbs x = Int.toNat x := by
  have : ¬ x < 0 := h
  omega

end TypeTheory
