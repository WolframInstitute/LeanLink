/- TypeTheory's number theory on the natural numbers, transcribed recursor by recursor, and proved to be Mathlib's.
That a transcription is TypeTheory's own definition is not assumed: NaturalFunctions.wls has TypeTheory's kernel check it,
by computation where it can. -/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace TypeTheory

noncomputable def mod (t s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => Bool.rec (motive := fun _ => ℕ) (r + 1) 0 (Nat.beq (r + 1) s)) t
noncomputable def quotient (t s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k q => Bool.rec (motive := fun _ => ℕ) q (q + 1) (Nat.beq (mod k s + 1) s)) t

theorem rec_beq {α : Type} (a b : ℕ) (f t : α) : Bool.rec (motive := fun _ => α) f t (Nat.beq a b) = if a = b then t else f := by
  cases h : Nat.beq a b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]

theorem mod_succ (t s : ℕ) : mod (t + 1) s = if mod t s + 1 = s then 0 else mod t s + 1 := rec_beq ..
theorem quotient_succ (t s : ℕ) : quotient (t + 1) s = if mod t s + 1 = s then quotient t s + 1 else quotient t s := rec_beq ..

theorem mod_add (t s : ℕ) : mod t s + s * quotient t s = t := by
  induction t with
  | zero => simp [mod, quotient]
  | succ t ih =>
    rw [mod_succ, quotient_succ]
    split_ifs with h
    · rw [Nat.mul_succ]; omega
    · omega
theorem mod_lt (t : ℕ) {s : ℕ} (hs : 0 < s) : mod t s < s := by
  induction t with
  | zero => simpa [mod] using hs
  | succ t ih => rw [mod_succ]; split_ifs <;> omega
theorem quotient_zero (t : ℕ) : quotient t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [quotient_succ, ite_eq_right (Nat.succ_ne_zero _), ih]

theorem mod_eq (t s : ℕ) : mod t s = t % s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have := mod_add t 0; rw [Nat.zero_mul] at this; rw [Nat.mod_zero]; exact this
  · exact ((Nat.div_mod_unique hs).mpr ⟨mod_add t s, mod_lt t hs⟩).2.symm
theorem quotient_eq (t s : ℕ) : quotient t s = t / s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [quotient_zero, Nat.div_zero]
  · exact ((Nat.div_mod_unique hs).mpr ⟨mod_add t s, mod_lt t hs⟩).1.symm
theorem powerMod_eq (a n m : ℕ) : mod (Nat.pow a n) m = a ^ n % m := mod_eq ..
theorem divisible_iff (n m : ℕ) : mod n m = 0 ↔ m ∣ n := by rw [mod_eq, Nat.dvd_iff_mod_eq_zero]

noncomputable def gcdFuel (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a _ => a) (fun _ g a b => Bool.rec (motive := fun _ => ℕ) (g b (mod a b)) a (Nat.beq b 0)) k
noncomputable def gcd (a b : ℕ) : ℕ := gcdFuel (b + 1) a b
theorem gcdFuel_eq (k : ℕ) : ∀ a b, b < k → gcdFuel k a b = Nat.gcd a b := by
  induction k with
  | zero => intro a b h; omega
  | succ k ih =>
    intro a b h
    rcases b with _ | b
    · exact (Nat.gcd_zero_right a).symm
    · have hm : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
      calc gcdFuel (k + 1) a (b + 1) = gcdFuel k (b + 1) (mod a (b + 1)) := rfl
        _ = Nat.gcd (b + 1) (a % (b + 1)) := by rw [mod_eq]; exact ih _ _ (by omega)
        _ = Nat.gcd a (b + 1) := by rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
theorem gcd_eq (a b : ℕ) : gcd a b = Nat.gcd a b := gcdFuel_eq _ _ _ (Nat.lt_succ_self b)
theorem lcm_eq (a b : ℕ) : quotient (Nat.mul a b) (gcd a b) = Nat.lcm a b := by rw [quotient_eq, gcd_eq]; first | done | rfl
theorem coprime_iff (a b : ℕ) : gcd a b = 1 ↔ Nat.Coprime a b := by rw [gcd_eq]

theorem prime_of (p : ℕ) (h : Nat.le 2 p) (hd : ∀ d, mod p d = 0 → d = 1 ∨ d = p) : Nat.Prime p :=
  Nat.prime_def.mpr ⟨h, fun d => hd d ∘ (divisible_iff p d).mpr⟩
theorem prime_two_le (p : ℕ) (h : Nat.Prime p) : Nat.le 2 p := h.two_le
theorem prime_divisor (p : ℕ) (h : Nat.Prime p) (d : ℕ) (hd : mod p d = 0) : d = 1 ∨ d = p :=
  (Nat.prime_def.mp h).2 d ((divisible_iff p d).mp hd)

noncomputable def fibonacciFrom (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a _ => a) (fun _ r a b => r b (a + b)) n
theorem fibonacciFrom_eq (n : ℕ) : ∀ m, fibonacciFrom n (Nat.fib m) (Nat.fib (m + 1)) = Nat.fib (m + n) := by
  induction n with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    calc fibonacciFrom (n + 1) (Nat.fib m) (Nat.fib (m + 1)) = fibonacciFrom n (Nat.fib (m + 1)) (Nat.fib m + Nat.fib (m + 1)) := rfl
      _ = Nat.fib (m + (n + 1)) := by rw [← Nat.fib_add_two, ih]; congr 1; omega
theorem fibonacci_eq (n : ℕ) : fibonacciFrom n 0 1 = Nat.fib n := by simpa using fibonacciFrom_eq n 0

noncomputable def factorial2From (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ a _ => a) (fun _ r i a b => r (i + 1) b ((i + 2) * a)) n
theorem factorial2From_eq (n : ℕ) : ∀ i, factorial2From n i (Nat.doubleFactorial i) (Nat.doubleFactorial (i + 1)) = Nat.doubleFactorial (i + n) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    calc factorial2From (n + 1) i (Nat.doubleFactorial i) (Nat.doubleFactorial (i + 1))
        = factorial2From n (i + 1) (Nat.doubleFactorial (i + 1)) ((i + 2) * Nat.doubleFactorial i) := rfl
      _ = Nat.doubleFactorial (i + (n + 1)) := by rw [← Nat.doubleFactorial_add_two, ih]; congr 1; omega
theorem factorial2_eq (n : ℕ) : factorial2From n 0 1 1 = Nat.doubleFactorial n := by simpa using factorial2From_eq n 0

noncomputable def subfactorialFrom (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ a _ => a) (fun _ r i a b => r (i + 1) b ((i + 1) * (a + b))) n
theorem subfactorialFrom_eq (n : ℕ) : ∀ i, subfactorialFrom n i (numDerangements i) (numDerangements (i + 1)) = numDerangements (i + n) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    calc subfactorialFrom (n + 1) i (numDerangements i) (numDerangements (i + 1))
        = subfactorialFrom n (i + 1) (numDerangements (i + 1)) ((i + 1) * (numDerangements i + numDerangements (i + 1))) := rfl
      _ = numDerangements (i + (n + 1)) := by rw [← numDerangements_add_two, ih]; congr 1; omega
theorem subfactorial_eq (n : ℕ) : subfactorialFrom n 0 1 0 = numDerangements n := by simpa using subfactorialFrom_eq n 0

noncomputable def stirlingS2 (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun k => Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq k 0))
    (fun _ row k => Nat.rec (motive := fun _ => ℕ) 0 (fun i _ => row i + (i + 1) * row (i + 1)) k) n
theorem stirlingS2_eq (n : ℕ) : ∀ k, stirlingS2 n k = Nat.stirlingSecond n k := by
  induction n with
  | zero => intro k; cases k <;> rfl
  | succ n ih =>
    intro k
    rcases k with _ | k
    · rfl
    · calc stirlingS2 (n + 1) (k + 1) = stirlingS2 n k + (k + 1) * stirlingS2 n (k + 1) := rfl
        _ = Nat.stirlingSecond (n + 1) (k + 1) := by rw [ih, ih, Nat.stirlingSecond_succ_succ, Nat.add_comm]

theorem catalan_eq (n : ℕ) : quotient (Nat.choose (2 * n) n) (n + 1) = catalan n := by
  rw [quotient_eq, catalan_eq_centralBinom_div]; rfl

noncomputable def divisorSum (k n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun d s => Bool.rec (motive := fun _ => ℕ) s (s + Nat.pow (d + 1) k) (Nat.beq (mod n (d + 1)) 0)) m
def sigma (k n : ℕ) : ℕ := ArithmeticFunction.sigma k n
theorem divisorSum_eq (k n m : ℕ) : divisorSum k n m = ∑ d ∈ Finset.Ico 1 (m + 1), if d ∣ n then d ^ k else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : divisorSum k n (m + 1) = if mod n (m + 1) = 0 then divisorSum k n m + (m + 1) ^ k else divisorSum k n m := rec_beq ..
    rw [h, Finset.sum_Ico_succ_top (by omega), ih]
    simp only [divisible_iff]
    split_ifs <;> simp
theorem divisorSigma_eq (k n : ℕ) : divisorSum k n n = sigma k n := by
  rw [divisorSum_eq, sigma, ArithmeticFunction.sigma_apply, ← Finset.sum_filter]; rfl

noncomputable def coprimeCount (n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun d s => Bool.rec (motive := fun _ => ℕ) s (s + 1) (Nat.beq (gcd (d + 1) n) 1)) m
theorem coprimeCount_eq (n m : ℕ) : coprimeCount n m = ((Finset.Ico 1 (1 + m)).filter n.Coprime).card := by
  rw [Finset.card_filter]
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : coprimeCount n (m + 1) = if gcd (m + 1) n = 1 then coprimeCount n m + 1 else coprimeCount n m := rec_beq ..
    rw [h, ← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih, Nat.add_comm 1 m]
    simp only [coprime_iff, Nat.coprime_comm]
    split_ifs <;> simp
theorem eulerPhi_eq (n : ℕ) : coprimeCount n n = Nat.totient n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [coprimeCount_eq]; exact Nat.filter_coprime_Ico_eq_totient n 1

/-- Composite, as Mathlib writes it: at least 2 and not prime. -/
def Composite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ Nat.Prime n
/-- `Nat.Perfect` counts the proper divisors, `σ 1 n = 2 n` all of them. -/
theorem perfect_iff (n : ℕ) : 1 ≤ n ∧ sigma 1 n = 2 * n ↔ Nat.Perfect n := by
  rw [sigma, ArithmeticFunction.sigma_one_apply]
  constructor
  · rintro ⟨h, hs⟩; exact (Nat.perfect_iff_sum_divisors_eq_two_mul h).mpr hs
  · intro h; exact ⟨h.2, (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h⟩

noncomputable def factorialPower (n k : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun j p => p * (n - j)) k
theorem factorialPower_eq (n k : ℕ) : factorialPower n k = Nat.descFactorial n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc factorialPower n (k + 1) = factorialPower n k * (n - k) := rfl
      _ = Nat.descFactorial n (k + 1) := by rw [ih, Nat.descFactorial_succ, Nat.mul_comm]

noncomputable def hyperfactorial (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun j p => (j + 1) ^ (j + 1) * p) n
def powerProduct (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ k
theorem hyperfactorial_eq (n : ℕ) : hyperfactorial n = powerProduct n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc hyperfactorial (n + 1) = (n + 1) ^ (n + 1) * hyperfactorial n := rfl
      _ = powerProduct (n + 1) := by rw [ih, powerProduct, powerProduct, Finset.prod_Icc_succ_top (by omega), Nat.mul_comm]

end TypeTheory
