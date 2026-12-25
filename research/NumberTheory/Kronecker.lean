/- JacobiSymbol and KroneckerSymbol at every pair of integers. Mathlib has no Kronecker symbol; it is composed here of Mathlib's
functions: the character ZMod.χ₈ for the factors 2 of the modulus, jacobiSym for its odd part, and a sign. -/
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import JacobiSymbol
import CountingFunctions
import IntegerCounting

namespace TypeTheory
/-- Kronecker's symbol: (a/0) is 1 for a = 1, -1, else 0; (a/2) is χ₈ a; (a over -1) is -1 for a < 0; (a/m) is Jacobi's for an odd m. -/
def kronecker (a n : ℤ) : ℤ :=
  (if a < 0 ∧ n < 0 then -1 else 1) *
    if n = 0 then (if a.natAbs = 1 then 1 else 0) else ZMod.χ₈ a ^ n.natAbs.factorization 2 * jacobiSym a (n.natAbs / 2 ^ n.natAbs.factorization 2)
theorem kroneckerOfTwo_eq (a : ℤ) (u e : ℕ) (hu : u = Int.toNat (Int.fmod a (Int.ofNat 8))) : kroneckerOfTwo u e = ZMod.χ₈ a ^ e := by
  have hf : Int.fmod a (Int.ofNat 8) = a % 8 := Int.fmod_eq_emod_of_nonneg a (by decide)
  rw [hf] at hu
  have h1 : kroneckerOfTwo u e = if e = 0 then 1 else if u % 2 = 0 then 0 else
      jacobiSign (Bool.and (Nat.beq (mod e 2) 1) (Bool.or (Nat.beq u 3) (Nat.beq u 5))) := by
    rw [← mod_eq u 2]
    exact (rec_beq e 0 _ _).trans (congr_arg (fun y : ℤ => if e = 0 then 1 else y) (rec_beq (mod u 2) 0 _ _))
  rw [h1, ZMod.χ₈_int_eq_if_mod_eight, jacobiSign_eq]
  simp only [mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
  by_cases h0 : e = 0
  · simp [h0]
  rw [ite_eq_right h0]
  by_cases h2 : u % 2 = 0
  · rw [ite_eq_left h2, ite_eq_left (by omega : a % 2 = 0), zero_pow h0]
  rw [ite_eq_right h2, ite_eq_right (by omega : ¬ a % 2 = 0)]
  by_cases h3 : a % 8 = 1 ∨ a % 8 = 7
  · rw [ite_eq_left h3, one_pow, ite_eq_right (by omega)]
  · rw [ite_eq_right h3]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [(Nat.even_iff.mpr h).neg_one_pow, ite_eq_right (by omega)]
    · rw [(Nat.odd_iff.mpr h).neg_one_pow, ite_eq_left (by omega)]
theorem kroneckerOfNatural_all (a : ℤ) (u s : ℕ) (residue : ℕ → ℕ) (hu : u = Int.toNat (Int.fmod a (Int.ofNat 8))) (hs : s = a.natAbs)
    (hr : ∀ m, residue m = Int.toNat (Int.fmod a (Int.ofNat m))) (n : ℕ) :
    kroneckerOfNatural u s residue n = if n = 0 then (if a.natAbs = 1 then 1 else 0) else ZMod.χ₈ a ^ n.factorization 2 * jacobiSym a (n / 2 ^ n.factorization 2) := by
  have e : kroneckerOfNatural u s residue n = if n = 0 then (if s = 1 then 1 else 0) else
      kroneckerOfTwo u (exponentWithin n 2 n) * jacobiWithin (2 * quotient n (2 ^ exponentWithin n 2 n)) (residue (quotient n (2 ^ exponentWithin n 2 n)))
        (quotient n (2 ^ exponentWithin n 2 n)) :=
    (rec_beq n 0 _ _).trans (congr_arg (fun x : ℤ => if n = 0 then x else _) (rec_beq s 1 _ _))
  rw [e, hs]
  by_cases h0 : n = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0, exponentWithin_factorization n 2 h0 Nat.prime_two, kroneckerOfTwo_eq a u _ hu, quotient_eq]
  have hodd : n / 2 ^ n.factorization 2 % 2 = 1 := by have := Nat.not_dvd_ordCompl Nat.prime_two h0; omega
  generalize n / 2 ^ n.factorization 2 = m at hodd
  have hpos : (0 : ℤ) < m := by omega
  have hf : Int.fmod a (Int.ofNat m) = a % m := Int.fmod_eq_emod_of_nonneg a (Int.natCast_nonneg m)
  have h1 := Int.emod_nonneg a hpos.ne'
  have h2 := Int.emod_lt_of_pos a hpos
  have hres : residue m < m := by rw [hr, hf]; omega
  rw [jacobiWithin_eq (2 * m) (residue m) m hodd hres (by omega), hr, hf, Int.toNat_of_nonneg h1, ← jacobiSym.mod_left]
theorem kronecker_eq (a n : ℤ) (u s : ℕ) (residue : ℕ → ℕ) (hu : u = Int.toNat (Int.fmod a (Int.ofNat 8))) (hs : s = Int.natAbs a)
    (hr : ∀ m, residue m = Int.toNat (Int.fmod a (Int.ofNat m))) :
    Int.mul (jacobiSign (Bool.and (Bool.not (Nat.beq (Int.toNat (Int.neg n)) 0)) (Bool.not (Nat.beq (Int.toNat (Int.neg a)) 0))))
      (kroneckerOfNatural u s residue (Nat.add (Int.toNat n) (Int.toNat (Int.neg n)))) = kronecker a n := by
  rw [natAbs_eq, kroneckerOfNatural_all a u s residue hu hs hr, jacobiSign_eq, kronecker]
  have hneg (x : ℤ) : Nat.beq (Int.toNat (Int.neg x)) 0 = true ↔ ¬ x < 0 := by
    rw [Nat.beq_eq]; show Int.toNat (-x) = 0 ↔ _; omega
  have : (Bool.and (Bool.not (Nat.beq (Int.toNat (Int.neg n)) 0)) (Bool.not (Nat.beq (Int.toNat (Int.neg a)) 0)) = true) ↔ (a < 0 ∧ n < 0) := by
    have h1 := hneg n; have h2 := hneg a
    cases hb : Nat.beq (Int.toNat (Int.neg n)) 0 <;> cases hc : Nat.beq (Int.toNat (Int.neg a)) 0 <;> simp_all
  simp only [this, Int.natAbs_eq_zero]; rfl

/- === it is Kronecker's symbol: Jacobi's at a positive odd modulus, χ₈ at 2, and multiplicative in the modulus === -/
theorem kronecker_jacobi (a : ℤ) (n : ℕ) (hn : n % 2 = 1) : kronecker a n = jacobiSym a n := by
  have h : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [kronecker, ite_eq_right (by omega), ite_eq_right (by omega), Int.natAbs_natCast, h]; simp
theorem kronecker_two (a : ℤ) : kronecker a 2 = ZMod.χ₈ a := by
  rw [kronecker, ite_eq_right (by omega), ite_eq_right (by omega), show (2 : ℤ).natAbs = 2 from rfl, Nat.prime_two.factorization_self]; simp
theorem kronecker_mul (a m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) : kronecker a (m * n) = kronecker a m * kronecker a n := by
  have hm' := Int.natAbs_ne_zero.mpr hm
  have hn' := Int.natAbs_ne_zero.mpr hn
  have o (k : ℕ) (hk : k ≠ 0) : k / 2 ^ k.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hk).ne'
  have : NeZero (m.natAbs / 2 ^ m.natAbs.factorization 2) := ⟨o _ hm'⟩
  have : NeZero (n.natAbs / 2 ^ n.natAbs.factorization 2) := ⟨o _ hn'⟩
  rw [kronecker, kronecker, kronecker, ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Int.natAbs_mul, Nat.ordCompl_mul,
    jacobiSym.mul_right, Nat.factorization_mul hm' hn', Finsupp.add_apply, pow_add]
  have s : (if a < 0 ∧ m * n < 0 then (-1 : ℤ) else 1) = (if a < 0 ∧ m < 0 then -1 else 1) * (if a < 0 ∧ n < 0 then -1 else 1) := by
    by_cases ha : a < 0
    · rcases lt_or_gt_of_ne hm with h1 | h1 <;> rcases lt_or_gt_of_ne hn with h2 | h2
      · simp [ha, h1, h2, (mul_pos_of_neg_of_neg h1 h2).not_gt]
      · simp [ha, h1, h2.not_gt, mul_neg_of_neg_of_pos h1 h2]
      · simp [ha, h1.not_gt, h2, mul_neg_of_pos_of_neg h1 h2]
      · simp [ha, h1.not_gt, h2.not_gt, (mul_pos h1 h2).not_gt]
    · simp [ha]
  rw [s]; ring

end TypeTheory
