/- More of TypeTheory's recursions on natural numbers, transcribed, and Mathlib's functions. A Boolean test is
Nat.beq, and quotient and mod are the transcriptions of Quotient and Mod. -/
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.Multiplicity
import JacobiSymbol
import RationalFunctions

namespace TypeTheory

theorem beq_rec {α : Type} (a b : ℕ) (f t : α) : Bool.rec (motive := fun _ => α) f t (Nat.beq a b) = if a = b then t else f := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl]; simp
  · have : Nat.beq a b = false := by
      cases hb : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [this, ite_eq_right h]

noncomputable def lengthWithin (t b : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ within m => Bool.rec (motive := fun _ => ℕ) (within (quotient m b) + 1) 0 (Nat.beq m 0)) t
/-- The number of digits of n in base b. -/
def digitsLength (n b : ℕ) : ℕ := (Nat.digits b n).length
theorem lengthWithin_eq (b : ℕ) (hb : 2 ≤ b) (t : ℕ) : ∀ m, m ≤ t → lengthWithin t b m = digitsLength m b := by
  induction t with
  | zero => intro m h; obtain rfl : m = 0 := by omega
            simp [lengthWithin, digitsLength]
  | succ t ih =>
    intro m h
    have e : lengthWithin (t + 1) b m = if m = 0 then 0 else lengthWithin t b (quotient m b) + 1 := beq_rec ..
    rw [e]
    by_cases h0 : m = 0
    · subst h0; simp [digitsLength]
    · have hm : 0 < m := Nat.pos_of_ne_zero h0
      have hd : m / b < m := Nat.div_lt_self hm hb
      rw [ite_eq_right h0, quotient_eq, ih _ (by omega), digitsLength, digitsLength, Nat.digits_of_two_le_of_pos hb hm, List.length_cons]
theorem integerLength_eq (n b : ℕ) (hb : Nat.le 2 b) : lengthWithin n b n = digitsLength n b := lengthWithin_eq b hb n n le_rfl
theorem bitLength_eq (n : ℕ) : lengthWithin n 2 n = Nat.size n := by
  rw [integerLength_eq n 2 (Nat.le_refl 2), digitsLength, Nat.digits_two_eq_bits, List.length_map, Nat.size_eq_bits_len]

theorem exponentWithin_spec (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    ∀ m, 0 < m → m ≤ t → b ^ exponentWithin t b m ∣ m ∧ ¬ b ^ (exponentWithin t b m + 1) ∣ m := by
  induction t with
  | zero => intro m h0 h; omega
  | succ t ih =>
    intro m h0 h
    have e : exponentWithin (t + 1) b m = if mod m b = 0 then exponentWithin t b (quotient m b) + 1 else 0 := beq_rec ..
    rw [e, mod_eq, quotient_eq]
    by_cases hm : m % b = 0
    · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
      have hbp : 0 < b := by omega
      have hq : 0 < q := Nat.pos_of_mul_pos_left h0
      have hlt : q < b * q := by nlinarith
      obtain ⟨h1, h2⟩ := ih q hq (by omega)
      rw [ite_eq_left hm, Nat.mul_div_cancel_left q hbp]
      constructor
      · rw [pow_succ']; exact Nat.mul_dvd_mul_left b h1
      · rw [pow_succ' b (_ + 1)]; exact fun h => h2 (Nat.dvd_of_mul_dvd_mul_left hbp h)
    · rw [ite_eq_right hm]
      exact ⟨by simp, fun h => hm (Nat.mod_eq_zero_of_dvd (by simpa using h))⟩
/-- The exponent of b in n. -/
noncomputable def exponent (b n : ℕ) : ℕ := multiplicity b n
theorem integerExponent_eq (n b : ℕ) (hn : Nat.le 1 n) (hb : Nat.le 2 b) : exponentWithin n b n = exponent b n :=
  (multiplicity_eq_of_dvd_of_not_dvd (exponentWithin_spec b hb n n hn le_rfl).1 (exponentWithin_spec b hb n n hn le_rfl).2).symm

noncomputable def stirlingCycles (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun k => Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq k 0))
    (fun j row k => Nat.rec (motive := fun _ => ℕ) 0 (fun i _ => row i + j * row (i + 1)) k) n
theorem stirlingCycles_eq (n : ℕ) : ∀ k, stirlingCycles n k = Nat.stirlingFirst n k := by
  induction n with
  | zero => intro k; cases k <;> rfl
  | succ n ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      calc stirlingCycles (n + 1) (k + 1) = stirlingCycles n k + n * stirlingCycles n (k + 1) := rfl
        _ = Nat.stirlingFirst (n + 1) (k + 1) := by rw [ih, ih, Nat.stirlingFirst_succ_succ, Nat.add_comm]
/-- The signed Stirling numbers of the first kind. -/
def stirlingS1 (n k : ℕ) : ℤ := (-1) ^ (n + k) * (Nat.stirlingFirst n k : ℤ)
theorem stirlingS1_eq (n k : ℕ) : Int.mul (Int.pow (Int.neg (Int.ofNat 1)) (n + k)) (Int.ofNat (Nat.stirlingFirst n k)) = stirlingS1 n k := rfl

/-- The Lucas numbers, by Fibonacci numbers: Mathlib has none of its own under a name we found. -/
def lucas (n : ℕ) : ℕ := 2 * Nat.fib (n + 1) - Nat.fib n
theorem fibonacciFrom_general (n : ℕ) : ∀ a b, fibonacciFrom n a b + a * Nat.fib n = a * Nat.fib (n + 1) + b * Nat.fib n := by
  induction n with
  | zero => intro a b; simp [fibonacciFrom]
  | succ n ih =>
    intro a b
    have h : fibonacciFrom (n + 1) a b = fibonacciFrom n b (a + b) := rfl
    have := ih b (a + b)
    rw [h, Nat.fib_add_two (n := n)]
    nlinarith
theorem lucas_eq (n : ℕ) : fibonacciFrom n 2 1 = lucas n := by
  have := fibonacciFrom_general n 2 1
  unfold lucas; omega
theorem lucas_recurrence (n : ℕ) : lucas 0 = 2 ∧ lucas 1 = 1 ∧ lucas (n + 2) = lucas n + lucas (n + 1) := by
  refine ⟨rfl, rfl, ?_⟩
  have h1 := Nat.fib_add_two (n := n)
  have h2 := Nat.fib_add_two (n := n + 1)
  have h3 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  unfold lucas; rw [show n + 1 + 1 = n + 2 from rfl, show n + 2 + 1 = n + 3 from rfl]
  rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at h2
  omega

/-- The harmonic numbers of order r. -/
def harmonicOfOrder (n r : ℕ) : ℚ := ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ r)⁻¹
theorem harmonic_zero_eq : Rat.ofInt (Int.ofNat 0) = harmonic 0 := rfl
theorem harmonic_step (n : ℕ) : Rat.add (harmonic n) (Rat.inv (Rat.ofInt (Int.ofNat (n + 1)))) = harmonic (n + 1) := (harmonic_succ n).symm

end TypeTheory
