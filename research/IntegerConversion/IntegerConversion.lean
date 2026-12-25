/- The facts about Lean's Int that the conversion of TypeTheory's Integers rests on. An element of Integers is the class
of a pair (a, b) of natural numbers, a - b, and pairs are related where a + d = c + b. -/
namespace IntegerConversion

def ofPair (a b : Nat) : Int := (a : Int) - (b : Int)

theorem respects (a b c d : Nat) (h : a + d = c + b) : ofPair a b = ofPair c d := by unfold ofPair; omega
theorem injective (a b c d : Nat) (h : ofPair a b = ofPair c d) : a + d = c + b := by unfold ofPair at h; omega
theorem ofNat (n : Nat) : ofPair n 0 = Int.ofNat n := by unfold ofPair; simp
theorem negSucc (n : Nat) : ofPair 0 (n + 1) = Int.negSucc n := by unfold ofPair; omega
theorem add (a b c d : Nat) : ofPair (a + c) (b + d) = ofPair a b + ofPair c d := by unfold ofPair; omega
theorem neg (a b : Nat) : ofPair b a = -ofPair a b := by unfold ofPair; omega
theorem mul (a b c d : Nat) : ofPair (a * c + b * d) (a * d + b * c) = ofPair a b * ofPair c d := by
  unfold ofPair
  simp only [Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_sub]
  omega
theorem le_of_eq_add (x y : Int) (n : Nat) (h : y = x + Int.ofNat n) : x ≤ y := by
  have : Int.ofNat n = (n : Int) := rfl
  omega
theorem eq_add_of_le (x y : Int) (h : x ≤ y) : ∃ n : Nat, y = x + Int.ofNat n :=
  ⟨(y - x).toNat, by have : Int.ofNat (y - x).toNat = ((y - x).toNat : Int) := rfl; omega⟩

end IntegerConversion
