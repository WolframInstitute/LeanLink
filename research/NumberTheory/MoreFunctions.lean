/- Sums of the first and last digits, digits that are integers, k primes further and the Fibonacci and Lucas polynomials. -/
import DigitFunctions
import Searches

namespace TypeTheory

/- === the first or the last digits === -/
theorem digitSum_step (m b : ℕ) (hb : 2 ≤ b) : digitSum m b = m % b + digitSum (m / b) b := by
  by_cases h : m = 0
  · subst h; simp [digitSum]
  · rw [digitSum, Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero h), List.sum_cons]; rfl
theorem digits_drop (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : ∀ n, Nat.digits b (n / b ^ i) = (Nat.digits b n).drop i := by
  induction i with
  | zero => intro n; simp
  | succ i ih =>
    intro n
    rw [_root_.pow_succ', ← Nat.div_div_eq_div_mul, ih]
    by_cases h : n = 0
    · subst h; simp
    · rw [Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero h), List.drop_succ_cons]
theorem digits_take (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : ∀ n, digitSum (n % b ^ i) b = ((Nat.digits b n).take i).sum := by
  induction i with
  | zero => intro n; simp [digitSum, Nat.mod_one]
  | succ i ih =>
    intro n
    rw [digitSum_step _ b hb, _root_.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]
    by_cases h : n = 0
    · subst h; simp
    · conv_rhs => rw [Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero h), List.take_succ_cons, List.sum_cons]
/-- The sum of the first k digits of n in base b, and of the last -k for k below 0. -/
def digitSumOf (n b : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then ((Nat.digits b n).drop ((Nat.digits b n).length - k.natAbs)).sum else ((Nat.digits b n).take k.natAbs).sum
theorem digitSum_first (n b : ℕ) (hb : Nat.le 2 b) (k : ℤ) (j : ℕ) (hj : j = Int.natAbs k) (h : Int.le (Int.ofNat 0) k) :
    digitSum (quotient n (b ^ Nat.sub (digitsLength n b) j)) b = digitSumOf n b k := by
  have h : 0 ≤ k := h
  rw [digitSumOf, ite_eq_left h, ← hj, quotient_eq, digitSum, digits_drop b hb]; rfl
theorem digitSum_last (n b : ℕ) (hb : Nat.le 2 b) (k : ℤ) (j : ℕ) (hj : j = Int.natAbs k) (h : ¬ Int.le (Int.ofNat 0) k) :
    digitSum (mod n (b ^ j)) b = digitSumOf n b k := by
  have h : ¬ 0 ≤ k := h
  rw [digitSumOf, ite_eq_right h, ← hj, mod_eq, digits_take b hb]

/- === integers as digits === -/
noncomputable def integerValueFrom (b : ℕ) (l : List ℤ) : ℤ → ℤ :=
  List.rec (motive := fun _ => ℤ → ℤ) (fun v => v) (fun d _ next v => next (Int.add (Int.mul v (Int.ofNat b)) d)) l
/-- The value of the digits l, the highest first, which are any integers. -/
def integerFromDigits (l : List ℤ) (b : ℕ) : ℤ := l.foldl (fun (v d : ℤ) => v * b + d) 0
theorem integerFromDigits_eq (l : List ℤ) (b : ℕ) : integerValueFrom b l (Int.ofNat 0) = integerFromDigits l b := by
  have h : ∀ (l : List ℤ) (v : ℤ), integerValueFrom b l v = l.foldl (fun (v d : ℤ) => v * b + d) v := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons d l ih => intro v; exact ih _
  exact h l 0
/-- On digits that are natural numbers it is Mathlib's Nat.ofDigits. -/
theorem integerFromDigits_natural (l : List ℕ) (b : ℕ) : integerFromDigits (l.map (fun (d : ℕ) => (d : ℤ))) b = (Nat.ofDigits b l.reverse : ℤ) := by
  have h : ∀ (l : List ℕ) (v : ℕ), (l.map (fun (d : ℕ) => (d : ℤ))).foldl (fun (v d : ℤ) => v * b + d) (v : ℤ) = ((valueFrom b l v : ℕ) : ℤ) := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons d l ih => intro v; rw [List.map_cons, List.foldl_cons]; exact_mod_cast ih (v * b + d)
  rw [integerFromDigits, ← Int.natCast_zero, h, fromDigits_eq]; norm_cast
def integerQuotientRemainder (x y : ℤ) : List ℤ := [Int.fdiv x y, Int.fmod x y]
theorem integerQuotientRemainder_eq (x y : ℤ) : [Int.fdiv x y, Int.fmod x y] = integerQuotientRemainder x y := rfl
def numeratorDenominator (q : ℚ) : List ℤ := [q.num, Int.ofNat q.den]
theorem numeratorDenominator_eq (q : ℚ) : [q.num, Int.ofNat q.den] = numeratorDenominator q := rfl

/- === k primes further === -/
theorem exists_nextPrime (x : ℤ) : ∃ y, isNextPrime x y := by
  by_cases h : Int.le (Int.ofNat 0) x
  · exact ⟨_, next_nonnegative x _ rfl h⟩
  · by_cases h2 : Nat.le (Int.natAbs x) 2
    · exact ⟨_, next_near x _ rfl h h2⟩
    · exact ⟨_, next_negative (fun d => decide (Nat.Prime d)) (fun _ => decide_eq_true_iff) x _ rfl h h2⟩
/-- The least prime of the integers above x. -/
noncomputable def integerNextPrime (x : ℤ) : ℤ := Classical.choose (exists_nextPrime x)
theorem integerNextPrime_eq (x y : ℤ) (h : isNextPrime x y) : y = integerNextPrime x := h.unique (Classical.choose_spec (exists_nextPrime x))
/-- k primes further, and -k primes back for k below 0. -/
noncomputable def primesFrom (x k : ℤ) (n : ℕ) : ℤ := (if 0 ≤ k then integerNextPrime else fun z => -integerNextPrime (-z))^[n] x
theorem primesFrom_zero (x k : ℤ) : x = primesFrom x k 0 := rfl
theorem primesFrom_up (x k : ℤ) (n : ℕ) (h : Int.le (Int.ofNat 0) k) : integerNextPrime (primesFrom x k n) = primesFrom x k (n + 1) := by
  have h : 0 ≤ k := h
  rw [primesFrom, primesFrom, ite_eq_left h, Function.iterate_succ_apply']
theorem primesFrom_down (x k : ℤ) (n : ℕ) (h : ¬ Int.le (Int.ofNat 0) k) :
    Int.neg (integerNextPrime (Int.neg (primesFrom x k n))) = primesFrom x k (n + 1) := by
  have h : ¬ 0 ≤ k := h
  rw [primesFrom, primesFrom, ite_eq_right h, Function.iterate_succ_apply']; rfl
/-- Back from x is the greatest prime below x. -/
theorem previousPrime_greatest (x : ℤ) : IsGreatest {z : ℤ | _root_.Prime z ∧ z < x} (-integerNextPrime (-x)) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ : isNextPrime (-x) (integerNextPrime (-x)) := Classical.choose_spec (exists_nextPrime (-x))
  have hp : ∀ z : ℤ, _root_.Prime z → _root_.Prime (-z) := fun z hz =>
    Int.prime_iff_natAbs_prime.mpr (by rw [Int.natAbs_neg]; exact Int.prime_iff_natAbs_prime.mp hz)
  refine ⟨⟨hp _ h1, by omega⟩, fun z ⟨hz, hx⟩ => ?_⟩
  have := h3 ⟨hp z hz, show -x < -z by omega⟩
  omega

/- === the Fibonacci and Lucas polynomials === -/
noncomputable def polynomialFrom (n x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a _ => a) (fun _ r a b => r b (x * b + a)) n
/-- The sequence from a and b with the step x u + v; Mathlib has no Fibonacci polynomials under a name we found. -/
def steps (x a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 => x * steps x a b (n + 1) + steps x a b n
def fibonacciPolynomial (n x : ℕ) : ℕ := steps x 0 1 n
def lucasPolynomial (n x : ℕ) : ℕ := steps x 2 x n
theorem polynomialFrom_eq (x a b n : ℕ) : ∀ k, polynomialFrom n x (steps x a b k) (steps x a b (k + 1)) = steps x a b (k + n) := by
  induction n with
  | zero => intro k; rfl
  | succ n ih => intro k; rw [show k + (n + 1) = k + 1 + n by omega, ← ih (k + 1)]; rfl
theorem fibonacciPolynomial_eq (n x : ℕ) : polynomialFrom n x 0 1 = fibonacciPolynomial n x := (polynomialFrom_eq x 0 1 n 0).trans (by rw [Nat.zero_add]; rfl)
theorem lucasPolynomial_eq (n x : ℕ) : polynomialFrom n x 2 x = lucasPolynomial n x := (polynomialFrom_eq x 2 x n 0).trans (by rw [Nat.zero_add]; rfl)
/-- At 1 they are the Fibonacci and Lucas numbers. -/
theorem polynomials_one (n : ℕ) : fibonacciPolynomial n 1 = Nat.fib n ∧ lucasPolynomial n 1 = lucas n := by
  have h : ∀ n, (fibonacciPolynomial n 1 = Nat.fib n ∧ fibonacciPolynomial (n + 1) 1 = Nat.fib (n + 1)) ∧
      (lucasPolynomial n 1 = lucas n ∧ lucasPolynomial (n + 1) 1 = lucas (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨⟨a, b⟩, c, d⟩ := ih
      refine ⟨⟨b, ?_⟩, d, ?_⟩
      · show 1 * fibonacciPolynomial (n + 1) 1 + fibonacciPolynomial n 1 = _
        rw [a, b, Nat.fib_add_two]; omega
      · show 1 * lucasPolynomial (n + 1) 1 + lucasPolynomial n 1 = _
        rw [c, d, (lucas_recurrence n).2.2]; omega
  exact ⟨(h n).1.1, (h n).2.1⟩

end TypeTheory
