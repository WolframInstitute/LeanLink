/- TypeTheory's searches: the next prime, an inverse and an order modulo m. Each tries numbers in turn, with a bound on
how many; the tests are Booleans with proofs that they are right. -/
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import PrimeFactors
import IntegerExtensions

namespace TypeTheory

noncomputable def primeSearch (p : ℕ → Bool) (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun k => k) (fun _ search k => Bool.rec (motive := fun _ => ℕ) (search (k + 1)) k (p k)) f
noncomputable def primeSearchDown (p : ℕ → Bool) (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun k => k) (fun _ search k => Bool.rec (motive := fun _ => ℕ) (search (k - 1)) k (p k)) f
noncomputable def firstFrom (t : ℕ → Bool) (c : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ search k => Bool.rec (motive := fun _ => ℕ) (search (k + 1)) k (t k)) c

/-- The first prime above n, as Mathlib numbers the primes from 0. -/
noncomputable def nextPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting n)
theorem nextPrime_least (n q : ℕ) (hq : q.Prime) (h : n < q) (first : ∀ r, n < r → r < q → ¬ r.Prime) : nextPrime n = q := by
  have hc : Nat.count Nat.Prime q = Nat.primeCounting n := by
    show _ = Nat.count Nat.Prime (n + 1)
    obtain ⟨d, rfl⟩ : ∃ d, q = n + 1 + d := ⟨q - (n + 1), by omega⟩
    rw [Nat.count_add, Nat.add_eq_left, Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi; exact first _ (by omega) (by have := Finset.mem_range.mp hi; omega)
  rw [nextPrime, ← hc, Nat.nth_count hq]
theorem nextPrime_nth (j : ℕ) : nextPrime (Nat.nth Nat.Prime j) = Nat.nth Nat.Prime (j + 1) := by
  show Nat.nth Nat.Prime (Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1)) = _
  rw [Nat.count_nth_succ (fun hf => absurd hf Nat.infinite_setOfPred_prime)]

section
variable (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ Nat.Prime d)
include hp
theorem primeSearch_spec (f : ℕ) : ∀ k q, q.Prime → k ≤ q → q < k + f →
    (primeSearch p f k).Prime ∧ k ≤ primeSearch p f k ∧ ∀ r, k ≤ r → r < primeSearch p f k → ¬ r.Prime := by
  induction f with
  | zero => intro k q _ h1 h2; omega
  | succ f ih =>
    intro k q hq h1 h2
    have e : primeSearch p (f + 1) k = if p k = true then k else primeSearch p f (k + 1) := rec_bool ..
    rw [e]
    by_cases hk : k.Prime
    · rw [ite_eq_left ((hp k).mpr hk)]; exact ⟨hk, le_rfl, fun r a b => by omega⟩
    · rw [ite_eq_right (fun h => hk ((hp k).mp h))]
      have : k ≠ q := fun h => hk (h ▸ hq)
      obtain ⟨a, b, c⟩ := ih (k + 1) q hq (by omega) (by omega)
      refine ⟨a, by omega, fun r h3 h4 => ?_⟩
      by_cases h5 : r = k
      · exact h5 ▸ hk
      · exact c r (by omega) h4
theorem nextPrime_eq (n : ℕ) : primeSearch p (n + 2) (n + 1) = nextPrime n := by
  obtain ⟨q, hq, h1, h2⟩ : ∃ q, q.Prime ∧ n + 1 ≤ q ∧ q < n + 1 + (n + 2) := by
    by_cases h : n = 0
    · subst h; exact ⟨2, Nat.prime_two, by omega, by omega⟩
    · obtain ⟨q, hq, a, b⟩ := Nat.exists_prime_lt_and_le_two_mul n h; exact ⟨q, hq, by omega, by omega⟩
  obtain ⟨a, b, c⟩ := primeSearch_spec p hp (n + 2) (n + 1) q hq h1 h2
  exact (nextPrime_least n _ a (by omega) (fun r x y => c r (by omega) y)).symm
theorem prime_eq (n : ℕ) (h : Nat.le 1 n) :
    Nat.rec (motive := fun _ => ℕ) 1 (fun _ q => primeSearch p (q + 2) (q + 1)) n = Nat.nth Nat.Prime (Nat.sub n 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h; omega⟩
  show _ = Nat.nth Nat.Prime m
  induction m with
  | zero =>
    show primeSearch p (1 + 2) (1 + 1) = _
    rw [nextPrime_eq p hp, nextPrime_least 1 2 Nat.prime_two (by omega) (fun r a b => by omega), Nat.nth_prime_zero_eq_two]
  | succ m ih =>
    have ih := ih (Nat.succ_le_succ (Nat.zero_le _))
    show primeSearch p (Nat.rec (motive := fun _ => ℕ) 1 (fun _ q => primeSearch p (q + 2) (q + 1)) (m + 1) + 2) _ = _
    rw [nextPrime_eq p hp, ih, nextPrime_nth]
/-- k steps to the next prime. -/
theorem nextPrimes_eq (n k : ℕ) (h : Nat.le 1 k) :
    Nat.rec (motive := fun _ => ℕ) n (fun _ q => primeSearch p (q + 2) (q + 1)) k = Nat.nth Nat.Prime (Nat.sub (Nat.primeCounting n + k) 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have : 1 ≤ k := h; omega⟩
  show _ = Nat.nth Nat.Prime (Nat.primeCounting n + m)
  induction m with
  | zero => exact nextPrime_eq p hp n
  | succ m ih =>
    have ih := ih (Nat.succ_le_succ (Nat.zero_le _))
    show primeSearch p (Nat.rec (motive := fun _ => ℕ) n (fun _ q => primeSearch p (q + 2) (q + 1)) (m + 1) + 2) _ = _
    rw [nextPrime_eq p hp, ih, nextPrime_nth]; rfl

theorem primeSearchDown_spec (f : ℕ) : ∀ k, 2 ≤ k → k ≤ f + 1 →
    (primeSearchDown p f k).Prime ∧ primeSearchDown p f k ≤ k ∧ ∀ r, primeSearchDown p f k < r → r ≤ k → ¬ r.Prime := by
  induction f with
  | zero => intro k h1 h2; omega
  | succ f ih =>
    intro k h1 h2
    have e : primeSearchDown p (f + 1) k = if p k = true then k else primeSearchDown p f (k - 1) := rec_bool ..
    rw [e]
    by_cases hk : k.Prime
    · rw [ite_eq_left ((hp k).mpr hk)]; exact ⟨hk, le_rfl, fun r a b => by omega⟩
    · rw [ite_eq_right (fun h => hk ((hp k).mp h))]
      have : k ≠ 2 := fun h => hk (h ▸ Nat.prime_two)
      obtain ⟨a, b, c⟩ := ih (k - 1) (by omega) (by omega)
      refine ⟨a, by omega, fun r h3 h4 => ?_⟩
      by_cases h5 : r = k
      · exact h5 ▸ hk
      · exact c r h3 (by omega)
end

/-- y is the least prime of the integers above x; -2, -3 and so on are primes. -/
def isNextPrime (x y : ℤ) : Prop := IsLeast {z : ℤ | _root_.Prime z ∧ x < z} y
theorem natPrime_int (n : ℕ) : _root_.Prime (n : ℤ) ↔ n.Prime := Nat.prime_iff_prime_int.symm
theorem nextPrime_spec (n : ℕ) : (nextPrime n).Prime ∧ n < nextPrime n ∧ ∀ r, n < r → r < nextPrime n → ¬ r.Prime := by
  have hp : ∀ d, decide (Nat.Prime d) = true ↔ Nat.Prime d := fun d => decide_eq_true_iff
  obtain ⟨q, hq, h1⟩ : ∃ q, n + 1 ≤ q ∧ q.Prime := Nat.exists_infinite_primes (n + 1)
  obtain ⟨a, b, c⟩ := primeSearch_spec _ hp (q + 1) (n + 1) q h1 hq (by omega)
  rw [nextPrime_least n _ a (by omega) (fun r x y => c r (by omega) y)]
  exact ⟨a, by omega, fun r x y => c r (by omega) y⟩
theorem next_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : Int.le (Int.ofNat 0) x) : isNextPrime x (Int.ofNat (nextPrime n)) := by
  have h : 0 ≤ x := h
  obtain ⟨a, b, c⟩ := nextPrime_spec n
  refine ⟨⟨(natPrime_int _).mpr a, show x < (nextPrime n : ℤ) by omega⟩, fun z ⟨hz, hx⟩ => ?_⟩
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
  by_contra hlt
  have hlt : ¬ (nextPrime n : ℤ) ≤ m := hlt
  exact c m (by omega) (by omega) ((natPrime_int m).mp hz)
theorem next_near (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ Int.le (Int.ofNat 0) x) (h2 : Nat.le n 2) : isNextPrime x (Int.ofNat 2) := by
  have h : ¬ 0 ≤ x := h
  have h2 : n ≤ 2 := h2
  refine ⟨⟨Int.prime_two, show x < (2 : ℤ) by omega⟩, fun z ⟨hz, hx⟩ => ?_⟩
  by_contra hlt
  have hlt : ¬ (2 : ℤ) ≤ z := hlt
  have := (Int.prime_iff_natAbs_prime.mp hz).two_le
  omega
theorem next_negative (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ Nat.Prime d) (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x)
    (h : ¬ Int.le (Int.ofNat 0) x) (h2 : ¬ Nat.le n 2) : isNextPrime x (Int.neg (Int.ofNat (primeSearchDown p n (Nat.sub n 1)))) := by
  have h : ¬ 0 ≤ x := h
  have h2 : ¬ n ≤ 2 := h2
  obtain ⟨a, b, c⟩ := primeSearchDown_spec p hp n (n - 1) (by omega) (by omega)
  change isNextPrime x (-((primeSearchDown p n (n - 1) : ℕ) : ℤ))
  refine ⟨⟨Int.prime_iff_natAbs_prime.mpr (by rw [Int.natAbs_neg]; exact a), by omega⟩, fun z ⟨hz, hx⟩ => ?_⟩
  by_contra hlt
  exact c z.natAbs (by omega) (by omega) (Int.prime_iff_natAbs_prime.mp hz)

theorem firstFrom_found (t : ℕ → Bool) (q : ℕ) (hq : t q = true) (c : ℕ) :
    ∀ k, k ≤ q → q < k + c → (∀ r, k ≤ r → r < q → t r ≠ true) → firstFrom t c k = q := by
  induction c with
  | zero => intro k _ _; omega
  | succ c ih =>
    intro k h1 h2 h3
    have e : firstFrom t (c + 1) k = if t k = true then k else firstFrom t c (k + 1) := rec_bool ..
    rw [e]
    by_cases h : k = q
    · subst h; rw [ite_eq_left hq]
    · rw [ite_eq_right (h3 k le_rfl (by omega))]; exact ih (k + 1) (by omega) (by omega) (fun r a b => h3 r (by omega) b)
theorem firstFrom_none (t : ℕ → Bool) (c : ℕ) : ∀ k, (∀ r, k ≤ r → r < k + c → t r ≠ true) → firstFrom t c k = 0 := by
  induction c with
  | zero => intro k _; rfl
  | succ c ih =>
    intro k h
    have e : firstFrom t (c + 1) k = if t k = true then k else firstFrom t c (k + 1) := rec_bool ..
    rw [e, ite_eq_right (h k le_rfl (by omega))]; exact ih (k + 1) (fun r a b => h r (by omega) (by omega))

theorem fmod_iff (a b : ℤ) (m : ℕ) : Int.fmod a (Int.ofNat m) = Int.fmod b (Int.ofNat m) ↔ (a : ZMod m) = (b : ZMod m) := by
  show Int.fmod a (m : ℤ) = Int.fmod b (m : ℤ) ↔ _
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg m), Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg m)]
  exact (ZMod.intCast_eq_intCast_iff a b m).symm

/-- The inverse of a modulo m, below m, and the order of a modulo m, 0 where it has none. -/
def inverse (a : ℤ) (m : ℕ) : ℕ := ((a : ZMod m)⁻¹).val
noncomputable def order (a : ℤ) (m : ℕ) : ℕ := orderOf (a : ZMod m)
theorem inverse_eq (a : ℤ) (m : ℕ) (hm : Nat.le 1 m) (ha : Int.gcd a (Int.ofNat m) = 1) (t : ℕ → Bool)
    (ht : ∀ k, t k = true ↔ Int.fmod (Int.mul a (Int.ofNat k)) (Int.ofNat m) = Int.fmod (Int.ofNat 1) (Int.ofNat m)) :
    firstFrom t m 0 = inverse a m := by
  have : NeZero m := ⟨by have : 1 ≤ m := hm; omega⟩
  have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_intCast_iff_isCoprime a m).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact ha))
  have ht : ∀ k, t k = true ↔ (a : ZMod m) * (k : ZMod m) = 1 := by
    intro k; rw [ht, fmod_iff]; show ((a * (k : ℤ) : ℤ) : ZMod m) = (((1 : ℕ) : ℤ) : ZMod m) ↔ _; push_cast; rfl
  refine firstFrom_found t _ ((ht _).mpr ?_) m 0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact ZMod.val_lt _) (fun r _ h1 h2 => ?_)
  · rw [inverse, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
  · have h3 : (r : ZMod m) = (a : ZMod m)⁻¹ := by
      have := congrArg ((a : ZMod m)⁻¹ * ·) ((ht r).mp h2)
      simpa only [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, mul_one] using this
    have h4 : r < m := h1.trans (ZMod.val_lt _)
    have : r = inverse a m := by rw [inverse, ← h3, ZMod.val_natCast, Nat.mod_eq_of_lt h4]
    omega
theorem order_eq (a : ℤ) (m : ℕ) (hm : Nat.le 1 m) (t : ℕ → Bool)
    (ht : ∀ k, t k = true ↔ Int.fmod (Int.pow a k) (Int.ofNat m) = Int.fmod (Int.ofNat 1) (Int.ofNat m)) :
    firstFrom t m 1 = order a m := by
  have : NeZero m := ⟨by have : 1 ≤ m := hm; omega⟩
  have ht : ∀ k, t k = true ↔ (a : ZMod m) ^ k = 1 := by
    intro k; rw [ht, fmod_iff]; show ((a ^ k : ℤ) : ZMod m) = (((1 : ℕ) : ℤ) : ZMod m) ↔ _; push_cast; rfl
  by_cases h : IsOfFinOrder (a : ZMod m)
  · have h0 : 0 < order a m := h.orderOf_pos
    have hle : order a m ≤ m := by
      have : orderOf (a : ZMod m) ≤ Fintype.card (ZMod m) := orderOf_le_card_univ
      rwa [ZMod.card] at this
    refine firstFrom_found t _ ((ht _).mpr (pow_orderOf_eq_one _)) m 1 h0 (Nat.lt_one_add_iff.mpr hle) (fun r h1 h2 h3 => ?_)
    exact pow_ne_one_of_lt_orderOf (by omega) h2 ((ht r).mp h3)
  · rw [order, orderOf_eq_zero h]
    exact firstFrom_none t m 1 (fun r h1 _ h3 => h (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, h1, (ht r).mp h3⟩))

end TypeTheory
