/- TypeTheory's functions of the bits of a number, transcribed, and Mathlib's. An integer below 0 has the bits of its two's
complement: those of -(n + 1) are those of n, inverted. -/
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Bitwise
import PrimeFactors
import IntegerExtensions

namespace TypeTheory

noncomputable def bitwiseWithin (t : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ within a b => Bool.rec (motive := fun _ => ℕ) (f (mod a 2) (mod b 2) + 2 * within (quotient a 2) (quotient b 2)) 0 (Nat.beq (a + b) 0)) t
theorem bitwiseWithin_eq (f : ℕ → ℕ → ℕ) (g : Bool → Bool → Bool) (h0 : g false false = false)
    (h : ∀ a b, f a.toNat b.toNat = (g a b).toNat) (t : ℕ) : ∀ a b, a + b ≤ t → bitwiseWithin t f a b = Nat.bitwise g a b := by
  induction t with
  | zero =>
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [Nat.bitwise_zero]; rfl
  | succ t ih =>
    intro a b hab
    have e : bitwiseWithin (t + 1) f a b = if a + b = 0 then 0 else f (mod a 2) (mod b 2) + 2 * bitwiseWithin t f (quotient a 2) (quotient b 2) := beq_rec ..
    rw [e]
    by_cases hz : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rw [Nat.bitwise_zero]; rfl
    · rw [ite_eq_right hz, mod_eq, mod_eq, quotient_eq, quotient_eq, ih _ _ (by omega)]
      have ha := Nat.bit_bodd_div2 a
      have hb := Nat.bit_bodd_div2 b
      conv_rhs => rw [← ha, ← hb, Nat.bitwise_bit h0, Nat.bit_val]
      rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd, h, Nat.div2_val, Nat.div2_val]; omega
theorem and_eq (a b : ℕ) : bitwiseWithin (a + b) (fun x y => x * y) a b = Nat.land a b :=
  bitwiseWithin_eq _ and rfl (by decide) _ a b le_rfl
theorem or_eq (a b : ℕ) : bitwiseWithin (a + b) (fun x y => quotient (x + y + 1) 2) a b = Nat.lor a b :=
  bitwiseWithin_eq _ or rfl (by intro a b; rw [quotient_eq]; revert a b; decide) _ a b le_rfl
theorem xor_eq (a b : ℕ) : bitwiseWithin (a + b) (fun x y => mod (x + y) 2) a b = Nat.xor a b :=
  bitwiseWithin_eq _ bne rfl (by intro a b; rw [mod_eq]; revert a b; decide) _ a b le_rfl

/-- The k-th bit of n, 0 or 1. -/
def bit (n k : ℕ) : ℕ := (Nat.testBit n k).toNat
theorem bit_eq (n k : ℕ) : mod (quotient n (2 ^ k)) 2 = bit n k := by rw [mod_eq, quotient_eq, bit, Nat.toNat_testBit]
theorem bit_one (n k : ℕ) (h : bit n k = 1) : n.testBit k = true := by
  revert h; unfold bit; cases n.testBit k <;> decide
theorem bit_zero (n k : ℕ) (h : ¬ bit n k = 1) : n.testBit k = false := by
  revert h; unfold bit; cases n.testBit k <;> decide
theorem shiftLeft_eq (n k : ℕ) : n * 2 ^ k = Nat.shiftLeft n k := (Nat.shiftLeft_eq n k).symm
theorem shiftRight_eq (n k : ℕ) : quotient n (2 ^ k) = Nat.shiftRight n k := by rw [quotient_eq]; exact (Nat.shiftRight_eq_div_pow n k).symm
theorem shiftLeft_once (n : ℕ) : 2 * n = Nat.shiftLeft n 1 := by rw [← shiftLeft_eq, _root_.pow_one, Nat.mul_comm]
theorem shiftRight_once (n : ℕ) : quotient n 2 = Nat.shiftRight n 1 := by rw [← shiftRight_eq, _root_.pow_one]

theorem add_power (k : ℕ) : ∀ n : ℕ, n.testBit k = false → n + 2 ^ k = n ||| 2 ^ k ∧ n + 2 ^ k = n ^^^ 2 ^ k := by
  induction k with
  | zero =>
    intro n h
    have e : Nat.bit true 0 = 2 ^ 0 := rfl
    rw [← Nat.bit_bodd_div2 n] at h ⊢
    rw [Nat.testBit_bit_zero] at h
    rw [h, ← e, Nat.lor_bit, Nat.xor_bit]; simp [Nat.bit_val]
  | succ k ih =>
    intro n h
    have e : Nat.bit false (2 ^ k) = 2 ^ (k + 1) := by rw [Nat.bit_val, _root_.pow_succ]; simp [Nat.mul_comm]
    rw [← Nat.bit_bodd_div2 n] at h ⊢
    rw [Nat.testBit_bit_succ] at h
    obtain ⟨h1, h2⟩ := ih _ h
    rw [← e, Nat.lor_bit, Nat.xor_bit, ← h1, ← h2]; simp only [Nat.bit_val]
    cases Nat.bodd n <;> simp <;> omega
theorem set_present (n k : ℕ) (h : bit n k = 1) : n = Nat.lor n (2 ^ k) := by
  have h := bit_one n k h
  refine Nat.eq_of_testBit_eq fun i => ?_
  show _ = (n ||| 2 ^ k).testBit i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [h]
  · simp [hi]
theorem set_absent (n k : ℕ) (h : ¬ bit n k = 1) : n + 2 ^ k = Nat.lor n (2 ^ k) := (add_power k n (bit_zero n k h)).1
theorem flip_absent (n k : ℕ) (h : ¬ bit n k = 1) : n + 2 ^ k = Nat.xor n (2 ^ k) := (add_power k n (bit_zero n k h)).2
theorem flip_present (n k : ℕ) (h : bit n k = 1) : Nat.sub n (2 ^ k) = Nat.xor n (2 ^ k) := by
  have h := bit_one n k h
  have hb : (n ^^^ 2 ^ k).testBit k = false := by rw [Nat.testBit_xor, h, Nat.testBit_two_pow]; simp
  have := (add_power k _ hb).2
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  show n - 2 ^ k = n ^^^ 2 ^ k
  omega
theorem clear_absent (n k : ℕ) (h : ¬ bit n k = 1) : n = Nat.ldiff n (2 ^ k) := by
  have h := bit_zero n k h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_ldiff, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [h]
  · simp [hi]
theorem clear_present (n k : ℕ) (h : bit n k = 1) : Nat.sub n (2 ^ k) = Nat.ldiff n (2 ^ k) := by
  rw [flip_present n k h]
  have h := bit_one n k h
  refine Nat.eq_of_testBit_eq fun i => ?_
  show (n ^^^ 2 ^ k).testBit i = _
  rw [Nat.testBit_ldiff, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [h]
  · simp [hi]

/- === integers, by the sign; n is the absolute value === -/
theorem below (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) : ∃ m : ℕ, x = Int.negSucc m ∧ n = m + 1 := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn h
  exact ⟨n - 1, by omega, by omega⟩
theorem less_of_not (x : ℤ) (h : ¬ Int.le (Int.ofNat 0) x) : less x (Int.ofNat 0) := by
  have h : ¬ 0 ≤ x := h
  show x < 0; omega
theorem natural_of (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : Int.le (Int.ofNat 0) x) : x = Int.ofNat n := by
  have h : 0 ≤ x := h
  show x = (n : ℤ); omega
def integerBit (x : ℤ) (k : ℕ) : ℕ := (Int.testBit x k).toNat
def power (k : ℕ) : ℤ := Int.ofNat (2 ^ k)
theorem not_eq (x : ℤ) : Int.sub (Int.neg (Int.ofNat 1)) x = Int.lnot x := by
  cases x with
  | ofNat n => show (-1 : ℤ) - (n : ℤ) = Int.negSucc n; omega
  | negSucc n => show (-1 : ℤ) - Int.negSucc n = (n : ℤ); omega
theorem get_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (k : ℕ) : Nat.sub 1 (bit (Nat.sub n 1) k) = integerBit x k := by
  obtain ⟨m, rfl, rfl⟩ := below x n hn h
  show 1 - (Nat.testBit m k).toNat = (!Nat.testBit m k).toNat
  cases Nat.testBit m k <;> rfl
theorem get_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) (k : ℕ) : bit n k = integerBit x k := by
  rw [nonnegative_eq x n hn h]; rfl
theorem set_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (k : ℕ) :
    Int.neg (Int.ofNat (Nat.ldiff (Nat.sub n 1) (2 ^ k) + 1)) = Int.lor x (power k) := by
  obtain ⟨m, rfl, rfl⟩ := below x n hn h; rfl
theorem set_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) (k : ℕ) :
    Int.ofNat (Nat.lor n (2 ^ k)) = Int.lor x (power k) := by
  rw [nonnegative_eq x n hn h]; rfl
theorem clear_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (k : ℕ) :
    Int.neg (Int.ofNat (Nat.lor (Nat.sub n 1) (2 ^ k) + 1)) = Int.ldiff x (power k) := by
  obtain ⟨m, rfl, rfl⟩ := below x n hn h; rfl
theorem clear_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) (k : ℕ) :
    Int.ofNat (Nat.ldiff n (2 ^ k)) = Int.ldiff x (power k) := by
  rw [nonnegative_eq x n hn h]; rfl
theorem flip_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (k : ℕ) :
    Int.neg (Int.ofNat (Nat.xor (Nat.sub n 1) (2 ^ k) + 1)) = Int.xor x (power k) := by
  obtain ⟨m, rfl, rfl⟩ := below x n hn h; rfl
theorem flip_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) (k : ℕ) :
    Int.ofNat (Nat.xor n (2 ^ k)) = Int.xor x (power k) := by
  rw [nonnegative_eq x n hn h]; rfl
theorem left_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (k : ℕ) :
    Int.neg (Int.ofNat (Nat.shiftLeft n k)) = Int.shiftLeft x k := by
  rw [(negative_eq x n hn h).1, ← shiftLeft_eq]
  show -((n * 2 ^ k : ℕ) : ℤ) = (-(n : ℤ)) <<< k
  rw [Int.shiftLeft_eq]; push_cast; ring
theorem left_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) (k : ℕ) :
    Int.ofNat (Nat.shiftLeft n k) = Int.shiftLeft x k := by
  rw [nonnegative_eq x n hn h]; rfl
/-- The right shift drops the bits of the absolute value: x / 2 ^ k rounded towards 0, where Int.shiftRight rounds down. -/
theorem right_negative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (k : ℕ) :
    Int.neg (Int.ofNat (Nat.shiftRight n k)) = Int.tdiv x (power k) := by
  rw [(negative_eq x n hn h).1, ← shiftRight_eq, quotient_eq]
  show -((n / 2 ^ k : ℕ) : ℤ) = Int.tdiv (-(n : ℤ)) ((2 ^ k : ℕ) : ℤ)
  rw [Int.neg_tdiv]; rfl
theorem right_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) (k : ℕ) :
    Int.ofNat (Nat.shiftRight n k) = Int.tdiv x (power k) := by
  rw [nonnegative_eq x n hn h, ← shiftRight_eq, quotient_eq]; rfl

theorem sub_land (a : ℕ) : ∀ b, Nat.sub a (Nat.land a b) = Nat.ldiff a b := by
  have key : ∀ b, (a &&& b) + Nat.ldiff a b = a := by
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro b
      by_cases ha : a = 0
      · subst ha; simp [Nat.ldiff]
      · have := ih (Nat.div2 a) (by rw [Nat.div2_val]; omega) (Nat.div2 b)
        have ea := Nat.bit_bodd_div2 a
        conv_lhs => rw [← ea, ← Nat.bit_bodd_div2 b, Nat.land_bit, Nat.ldiff_bit]
        conv_rhs => rw [← ea, ← this]
        simp only [Nat.bit_val]
        cases Nat.bodd a <;> cases Nat.bodd b <;> simp <;> omega
  intro b
  show a - (a &&& b) = _
  have := key b; omega

section
variable (x y : ℤ) (n m : ℕ) (hn : n = Int.natAbs x) (hm : m = Int.natAbs y)
include hn hm
theorem and_both (h : Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) : Int.ofNat (Nat.land n m) = Int.land x y := by
  rw [natural_of x n hn h, natural_of y m hm g]; rfl
theorem and_left (h : Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) : Int.ofNat (Nat.sub n (Nat.land n (Nat.sub m 1))) = Int.land x y := by
  obtain ⟨b, rfl, rfl⟩ := below y m hm (less_of_not y g)
  rw [natural_of x n hn h, sub_land]; rfl
theorem and_right (h : ¬ Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) : Int.ofNat (Nat.sub m (Nat.land m (Nat.sub n 1))) = Int.land x y := by
  obtain ⟨a, rfl, rfl⟩ := below x n hn (less_of_not x h)
  rw [natural_of y m hm g, sub_land]; rfl
theorem and_neither (h : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) :
    Int.neg (Int.ofNat (Nat.lor (Nat.sub n 1) (Nat.sub m 1) + 1)) = Int.land x y := by
  obtain ⟨a, rfl, rfl⟩ := below x n hn (less_of_not x h)
  obtain ⟨b, rfl, rfl⟩ := below y m hm (less_of_not y g); rfl
theorem or_both (h : Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) : Int.ofNat (Nat.lor n m) = Int.lor x y := by
  rw [natural_of x n hn h, natural_of y m hm g]; rfl
theorem or_left (h : Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) :
    Int.neg (Int.ofNat (Nat.sub (Nat.sub m 1) (Nat.land (Nat.sub m 1) n) + 1)) = Int.lor x y := by
  obtain ⟨b, rfl, rfl⟩ := below y m hm (less_of_not y g)
  rw [natural_of x n hn h, sub_land]; rfl
theorem or_right (h : ¬ Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) :
    Int.neg (Int.ofNat (Nat.sub (Nat.sub n 1) (Nat.land (Nat.sub n 1) m) + 1)) = Int.lor x y := by
  obtain ⟨a, rfl, rfl⟩ := below x n hn (less_of_not x h)
  rw [natural_of y m hm g, sub_land]; rfl
theorem or_neither (h : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) :
    Int.neg (Int.ofNat (Nat.land (Nat.sub n 1) (Nat.sub m 1) + 1)) = Int.lor x y := by
  obtain ⟨a, rfl, rfl⟩ := below x n hn (less_of_not x h)
  obtain ⟨b, rfl, rfl⟩ := below y m hm (less_of_not y g); rfl
theorem xor_both (h : Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) : Int.ofNat (Nat.xor n m) = Int.xor x y := by
  rw [natural_of x n hn h, natural_of y m hm g]; rfl
theorem xor_left (h : Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) : Int.neg (Int.ofNat (Nat.xor n (Nat.sub m 1) + 1)) = Int.xor x y := by
  obtain ⟨b, rfl, rfl⟩ := below y m hm (less_of_not y g)
  rw [natural_of x n hn h]; rfl
theorem xor_right (h : ¬ Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) : Int.neg (Int.ofNat (Nat.xor (Nat.sub n 1) m + 1)) = Int.xor x y := by
  obtain ⟨a, rfl, rfl⟩ := below x n hn (less_of_not x h)
  rw [natural_of y m hm g]; rfl
theorem xor_neither (h : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) : Int.ofNat (Nat.xor (Nat.sub n 1) (Nat.sub m 1)) = Int.xor x y := by
  obtain ⟨a, rfl, rfl⟩ := below x n hn (less_of_not x h)
  obtain ⟨b, rfl, rfl⟩ := below y m hm (less_of_not y g); rfl
end

end TypeTheory
