/- The facts about Lean's Rat that the conversion of TypeTheory's Rationals rests on. An element of Rationals is the class
of a pair (x, d) of an integer and a natural number, x / (d + 1). The integers here are Lean's. -/
import IntegerConversion
namespace RationalConversion

def ofPair (x : Int) (d : Nat) : Rat := mkRat x (d + 1)

theorem respects (x y : Int) (d e : Nat) (h : x * Int.ofNat (e + 1) = y * Int.ofNat (d + 1)) : ofPair x d = ofPair y e :=
  (Rat.mkRat_eq_iff (Nat.succ_ne_zero d) (Nat.succ_ne_zero e)).mpr h
theorem injective (x y : Int) (d e : Nat) (h : ofPair x d = ofPair y e) : x * Int.ofNat (e + 1) = y * Int.ofNat (d + 1) :=
  (Rat.mkRat_eq_iff (Nat.succ_ne_zero d) (Nat.succ_ne_zero e)).mp h
theorem ofRat (q : Rat) : ofPair q.num (q.den - 1) = q := by
  unfold ofPair; rw [Nat.sub_add_cancel q.den_pos, Rat.mkRat_self]
theorem ofInt (x : Int) : ofPair x 0 = (x : Rat) := by unfold ofPair; rw [Rat.mkRat_one]
theorem neg (x : Int) (d : Nat) : ofPair (-x) d = -ofPair x d := (Rat.neg_mkRat x (d + 1)).symm
theorem den (d e : Nat) : d * e + d + e + 1 = (d + 1) * (e + 1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
theorem add (x y : Int) (d e : Nat) :
    ofPair (x * Int.ofNat (e + 1) + y * Int.ofNat (d + 1)) (d * e + d + e) = ofPair x d + ofPair y e := by
  unfold ofPair; rw [den]
  exact (Rat.mkRat_add_mkRat x y (Nat.succ_ne_zero d) (Nat.succ_ne_zero e)).symm
theorem mul (x y : Int) (d e : Nat) : ofPair (x * y) (d * e + d + e) = ofPair x d * ofPair y e := by
  unfold ofPair; rw [den]; exact (Rat.mkRat_mul_mkRat x y (d + 1) (e + 1)).symm
theorem nonneg (n d : Nat) : 0 ≤ ofPair (Int.ofNat n) d := by
  unfold ofPair; rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg (d + 1))
/-- The order, under a name of its own. -/
def le (x y : Rat) : Prop := x ≤ y

theorem le_of_eq_add (x y : Rat) (n d : Nat) (h : y = x + ofPair (Int.ofNat n) d) : le x y := by
  have := Rat.add_le_add_left (c := x) |>.mpr (nonneg n d)
  rw [Rat.add_zero, ← h] at this; exact this
theorem eq_add_of_le (x y : Rat) (h : le x y) : ∃ n d : Nat, y = x + ofPair (Int.ofNat n) d := by
  have h0 : 0 ≤ y - x := (Rat.le_iff_sub_nonneg x y).mp h
  refine ⟨(y - x).num.toNat, (y - x).den - 1, ?_⟩
  have hn : Int.ofNat (y - x).num.toNat = (y - x).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  rw [hn, ofRat, Rat.sub_eq_add_neg, Rat.add_comm y, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-- The inverse of 0 is 0, and otherwise the inverse is the one number whose product with x is 1. -/
theorem inv_zero : ofPair (IntegerConversion.ofPair 0 0) 0 = (ofPair (IntegerConversion.ofPair 0 0) 0)⁻¹ := by
  rw [show ofPair (IntegerConversion.ofPair 0 0) 0 = 0 from by decide, Rat.inv_zero]
theorem inv_of_mul (x y : Rat) (h : x * y = ofPair (IntegerConversion.ofPair 1 0) 0) : y = x⁻¹ := by
  rw [show ofPair (IntegerConversion.ofPair 1 0) 0 = 1 from by decide] at h
  have hx : x ≠ 0 := by rintro rfl; rw [Rat.zero_mul] at h; exact absurd h (by decide)
  calc y = x⁻¹ * x * y := by rw [Rat.inv_mul_cancel x hx, Rat.one_mul]
    _ = x⁻¹ := by rw [Rat.mul_assoc, h, Rat.mul_one]

end RationalConversion
