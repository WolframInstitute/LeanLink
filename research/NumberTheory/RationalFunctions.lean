/- TypeTheory's functions of a rational, each lifted from the pair (x, d) of x / (d + 1), on the images of the pairs in
Lean's Rat. -/
import Mathlib.Data.Rat.Floor
import RationalConversion
import IntegerFunctions

namespace TypeTheory

theorem fdiv_ofNat (x : ℤ) (n : ℕ) : Int.fdiv x (Int.ofNat n) = x / (n : ℤ) := Int.fdiv_eq_ediv_of_nonneg x (Int.natCast_nonneg n)
theorem floor_ofPair (x : ℤ) (d : ℕ) : Int.fdiv x (Int.ofNat (d + 1)) = Rat.floor (RationalConversion.ofPair x d) := by
  have h : RationalConversion.ofPair x d = (x : ℚ) / ((d + 1 : ℕ) : ℚ) := Rat.mkRat_eq_div x (d + 1)
  rw [h, fdiv_ofNat]
  exact (Rat.floor_intCast_div_natCast x (d + 1)).symm
/-- Mathlib's floor and ceiling of a rational. -/
def floor (q : ℚ) : ℤ := ⌊q⌋
def ceiling (q : ℚ) : ℤ := ⌈q⌉
theorem floor_eq (q : ℚ) : Rat.floor q = floor q := rfl
theorem ceiling_eq (q : ℚ) : Int.neg (floor (Rat.neg q)) = ceiling q := by
  show -⌊-q⌋ = ⌈q⌉
  rw [Int.floor_neg, neg_neg]

theorem mkRat_eq (x : ℤ) (d : ℕ) : RationalConversion.ofPair x d = Rat.normalize x (d + 1) (Nat.succ_ne_zero d) :=
  (Rat.normalize_eq_mkRat (Nat.succ_ne_zero d)).symm
theorem numerator_ofPair (x : ℤ) (d : ℕ) :
    Int.fdiv x (Int.ofNat (Nat.gcd (Int.natAbs x) (d + 1))) = Rat.num (RationalConversion.ofPair x d) := by
  rw [mkRat_eq, Rat.normalize_eq, fdiv_ofNat]
theorem denominator_ofPair (x : ℤ) (d : ℕ) :
    Nat.div (d + 1) (Nat.gcd (Int.natAbs x) (d + 1)) = Rat.den (RationalConversion.ofPair x d) := by
  rw [mkRat_eq, Rat.normalize_eq]; rfl

end TypeTheory
