/- TypeTheory's functions of an integer that it defines by the sign and the absolute value, one lemma for each branch. n is
the absolute value, with a proof that it is. -/
import Mathlib.Data.Int.Fib.Basic
import RationalRounding

namespace TypeTheory

theorem negative_eq (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) : x = -(n : ℤ) ∧ 1 ≤ n := by
  have h : x < 0 := h
  omega
theorem nonnegative_eq (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) : x = (n : ℤ) := by
  have h : ¬ x < 0 := h
  omega
theorem sign_even (n : ℕ) (h : mod n 2 = 0) : (-1 : ℤ) ^ n = 1 := by
  rw [mod_eq] at h; exact Even.neg_one_pow (Nat.even_iff.mpr h)
theorem sign_odd (n : ℕ) (h : mod n 2 = 1) : (-1 : ℤ) ^ n = -1 := by
  rw [mod_eq] at h; exact Odd.neg_one_pow (Nat.odd_iff.mpr h)
theorem mod_two (n : ℕ) : mod n 2 = 0 ∨ mod n 2 = 1 := by rw [mod_eq]; exact Nat.mod_two_eq_zero_or_one n

theorem fib_even (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (e : mod n 2 = 0) :
    Int.neg (Int.ofNat (Nat.fib n)) = Int.fib x := by
  rw [(negative_eq x n hn h).1, Int.fib_neg_natCast, _root_.pow_succ, sign_even n e]; show -(Nat.fib n : ℤ) = _; ring
theorem fib_odd (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (e : ¬ mod n 2 = 0) :
    Int.ofNat (Nat.fib n) = Int.fib x := by
  rw [(negative_eq x n hn h).1, Int.fib_neg_natCast, _root_.pow_succ, sign_odd n ((mod_two n).resolve_left e)]; show (Nat.fib n : ℤ) = _; ring
theorem fib_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) : Int.ofNat (Nat.fib n) = Int.fib x := by
  rw [nonnegative_eq x n hn h]; rfl

/-- The Lucas numbers at the integers, by Mathlib's Fibonacci numbers there. -/
def integerLucas (x : ℤ) : ℤ := 2 * Int.fib (x + 1) - Int.fib x
theorem lucas_negative (n : ℕ) (h1 : 1 ≤ n) : integerLucas (-(n : ℤ)) = (-1) ^ n * (lucas n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have a : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
  have b : (lucas (m + 1) : ℤ) = 2 * (Nat.fib m : ℤ) + Nat.fib (m + 1) := by
    have h2 := Nat.fib_add_two (n := m)
    have : lucas (m + 1) = 2 * Nat.fib m + Nat.fib (m + 1) := by unfold lucas; rw [show m + 1 + 1 = m + 2 from rfl]; omega
    rw [this]; push_cast; ring
  rw [integerLucas, a, Int.fib_neg_natCast, Int.fib_neg_natCast, b]; ring
theorem lucas_odd (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (e : mod n 2 = 1) :
    Int.neg (Int.ofNat (lucas n)) = integerLucas x := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn h
  rw [hx, lucas_negative n h1, sign_odd n e]; show -(lucas n : ℤ) = _; ring
theorem lucas_even (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (e : ¬ mod n 2 = 1) :
    Int.ofNat (lucas n) = integerLucas x := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn h
  rw [hx, lucas_negative n h1, sign_even n ((mod_two n).resolve_right e)]; show (lucas n : ℤ) = _; ring
theorem lucas_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) : Int.ofNat (lucas n) = integerLucas x := by
  rw [nonnegative_eq x n hn h]
  have h3 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  show (lucas n : ℤ) = 2 * Int.fib ((n + 1 : ℕ) : ℤ) - Int.fib (n : ℤ)
  rw [Int.fib_natCast, Int.fib_natCast]; unfold lucas; omega

/-- The bits an integer needs in two's complement, without the sign: those of n for n and for -(n + 1). -/
def integerBits : ℤ → ℕ
  | Int.ofNat n => Nat.size n
  | Int.negSucc n => Nat.size n
theorem bits_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) : Nat.size (Nat.sub n 1) = integerBits x := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hx]; rfl
theorem bits_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) : Nat.size n = integerBits x := by
  rw [nonnegative_eq x n hn h]; rfl

/-- (r - 2) n² - (r - 4) n over 2, and n (n + 1) over 2; the divisions are exact. -/
def triangular (n : ℤ) : ℤ := n * (n + 1) / 2
def polygonal (r n : ℤ) : ℤ := ((r - 2) * n ^ 2 - (r - 4) * n) / 2
theorem triangular_exact (n : ℤ) : 2 * triangular n = n * (n + 1) := Int.mul_ediv_cancel' (Int.even_mul_succ_self n).two_dvd
theorem polygonal_exact (r n : ℤ) : 2 * polygonal r n = (r - 2) * n ^ 2 - (r - 4) * n := by
  refine Int.mul_ediv_cancel' ?_
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  exact ⟨(r - 2) * m + n, by linear_combination (r - 2) * hm⟩
theorem triangular_eq (n : ℤ) : Int.fdiv (Int.mul n (Int.add n (Int.ofNat 1))) (Int.ofNat 2) = triangular n := fdiv_ofNat _ 2
theorem polygonal_eq (r n : ℤ) : Int.fdiv (Int.add (Int.mul (Int.sub r (Int.ofNat 2)) (Int.pow n 2))
    (Int.mul (Int.neg (Int.sub r (Int.ofNat 4))) n)) (Int.ofNat 2) = polygonal r n := by
  rw [fdiv_ofNat, polygonal]
  show ((r - 2) * n ^ 2 + -(r - 4) * n) / 2 = _
  rw [neg_mul, ← sub_eq_add_neg]

end TypeTheory
