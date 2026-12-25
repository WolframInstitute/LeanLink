/- TypeTheory's JacobiSymbol, Kronecker's symbol of two integers computed by reciprocity, transcribed on the images of its
arguments in Int, and proved to be Mathlib's jacobiSym at every odd modulus: at a negative one with the sign Wolfram's has,
-1 where both arguments are negative. -/
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import IntegerFunctions

namespace TypeTheory

noncomputable def jacobiSign (b : Bool) : ℤ := Bool.rec (motive := fun _ => ℤ) (Int.ofNat 1) (Int.neg (Int.ofNat 1)) b
noncomputable def jacobiWithin (t : ℕ) : ℕ → ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => Int.ofNat 0)
    (fun _ within r m => Bool.rec (motive := fun _ => ℤ)
      (Bool.rec (motive := fun _ => ℤ)
        (Int.mul (jacobiSign (Nat.beq (mod r 4 + mod m 4) 6)) (within (mod m r) r))
        (Int.mul (jacobiSign (Bool.or (Nat.beq (mod m 8) 3) (Nat.beq (mod m 8) 5))) (within (quotient r 2) m))
        (Nat.beq (mod r 2) 0))
      (Bool.rec (motive := fun _ => ℤ) (Int.ofNat 0) (Int.ofNat 1) (Nat.beq m 1))
      (Nat.beq r 0)) t
noncomputable def exponentWithin (t b : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ within m => Bool.rec (motive := fun _ => ℕ) 0 (within (quotient m b) + 1) (Nat.beq (mod m b) 0)) t
noncomputable def kroneckerOfTwo (r e : ℕ) : ℤ :=
  Bool.rec (motive := fun _ => ℤ)
    (Bool.rec (motive := fun _ => ℤ)
      (jacobiSign (Bool.and (Nat.beq (mod e 2) 1) (Bool.or (Nat.beq r 3) (Nat.beq r 5)))) (Int.ofNat 0) (Nat.beq (mod r 2) 0))
    (Int.ofNat 1) (Nat.beq e 0)
/-- `u` is the residue of the numerator modulo 8, `s` its absolute value and `residue m` its residue modulo `m`. -/
noncomputable def kroneckerOfNatural (u s : ℕ) (residue : ℕ → ℕ) (n : ℕ) : ℤ :=
  Bool.rec (motive := fun _ => ℤ)
    (Int.mul (kroneckerOfTwo u (exponentWithin n 2 n))
      (jacobiWithin (2 * quotient n (2 ^ exponentWithin n 2 n)) (residue (quotient n (2 ^ exponentWithin n 2 n)))
        (quotient n (2 ^ exponentWithin n 2 n))))
    (Bool.rec (motive := fun _ => ℤ) (Int.ofNat 0) (Int.ofNat 1) (Nat.beq s 1)) (Nat.beq n 0)

theorem jacobiSign_eq (b : Bool) : jacobiSign b = if b = true then -1 else 1 := by cases b <;> rfl
theorem jacobiWithin_succ (t r m : ℕ) : jacobiWithin (t + 1) r m =
    if r = 0 then (if m = 1 then 1 else 0)
    else if r % 2 = 0 then jacobiSign (Bool.or (Nat.beq (mod m 8) 3) (Nat.beq (mod m 8) 5)) * jacobiWithin t (r / 2) m
    else jacobiSign (Nat.beq (mod r 4 + mod m 4) 6) * jacobiWithin t (m % r) r := by
  rw [← mod_eq r 2, ← mod_eq m r, ← quotient_eq r 2]
  exact (rec_beq r 0 _ _).trans (congr_arg₂ (fun x y : ℤ => if r = 0 then x else y) (rec_beq m 1 _ _) (rec_beq (mod r 2) 0 _ _))

theorem jacobiWithin_eq (t : ℕ) : ∀ r m, m % 2 = 1 → r < m → r + m ≤ t → jacobiWithin t r m = jacobiSym r m := by
  induction t with
  | zero => intro r m _ _ h; omega
  | succ t ih =>
    intro r m hm hr ht
    rw [jacobiWithin_succ]
    split_ifs with h0 h1 h2
    · subst h0 h1; simp
    · subst h0; rw [Nat.cast_zero, jacobiSym.zero_left (by omega)]
    · rw [ih (r / 2) m hm (by omega) (by omega), jacobiSign_eq, ← jacobiSym.even_odd (a := r) (by omega) hm]
      simp only [mod_eq, Bool.or_eq_true, Nat.beq_eq]
      push_cast
      split_ifs <;> simp
    · have hlt := Nat.mod_lt m (Nat.pos_of_ne_zero h0)
      rw [ih (m % r) r (by omega) hlt (by omega), jacobiSign_eq, ← jacobiSym.quadratic_reciprocity_if (a := r) (by omega) hm,
        Int.natCast_mod, ← jacobiSym.mod_left]
      simp only [mod_eq, Nat.beq_eq]
      have : r % 4 + m % 4 = 6 ↔ r % 4 = 3 ∧ m % 4 = 3 := by omega
      simp only [this]
      split_ifs <;> simp

theorem exponentWithin_odd (t n : ℕ) (hn : n % 2 = 1) : exponentWithin t 2 n = 0 := by
  cases t with
  | zero => rfl
  | succ t => exact (rec_beq (mod n 2) 0 _ _).trans (by rw [mod_eq, hn]; rfl)

theorem kroneckerOfNatural_eq (a : ℤ) (u s : ℕ) (residue : ℕ → ℕ)
    (hr : ∀ m, residue m = Int.toNat (Int.fmod a (Int.ofNat m))) (n : ℕ) (hn : n % 2 = 1) :
    kroneckerOfNatural u s residue n = jacobiSym a n := by
  have hpos : (0 : ℤ) < n := by omega
  have h : kroneckerOfNatural u s residue n = kroneckerOfTwo u 0 * jacobiWithin (2 * n) (residue n) n := by
    refine (rec_beq n 0 _ _).trans ?_
    rw [exponentWithin_odd n n hn, quotient_eq, Nat.pow_zero, Nat.div_one, ite_eq_right (by omega)]; rfl
  have hf : Int.fmod a (Int.ofNat n) = a % n := Int.fmod_eq_emod_of_nonneg a (Int.natCast_nonneg n)
  have h1 := Int.emod_nonneg a hpos.ne'
  have h2 := Int.emod_lt_of_pos a hpos
  have hres : residue n < n := by rw [hr, hf]; omega
  rw [h, jacobiWithin_eq (2 * n) (residue n) n hn hres (by omega), hr, hf, Int.toNat_of_nonneg h1, ← jacobiSym.mod_left]
  exact one_mul _

/-- Kronecker's symbol at an odd integer: the sign of a negative modulus, and Mathlib's Jacobi symbol. -/
def signedJacobi (a n : ℤ) : ℤ := (if a < 0 ∧ n < 0 then -1 else 1) * jacobiSym a n.natAbs
theorem jacobi_eq (a n : ℤ) (u s : ℕ) (residue : ℕ → ℕ)
    (hr : ∀ m, residue m = Int.toNat (Int.fmod a (Int.ofNat m))) (hn : Odd n) :
    Int.mul (jacobiSign (Bool.and (Bool.not (Nat.beq (Int.toNat (Int.neg n)) 0)) (Bool.not (Nat.beq (Int.toNat (Int.neg a)) 0))))
      (kroneckerOfNatural u s residue (Nat.add (Int.toNat n) (Int.toNat (Int.neg n)))) = signedJacobi a n := by
  have hodd : n.natAbs % 2 = 1 := Nat.odd_iff.mp (Int.natAbs_odd.mpr hn)
  rw [natAbs_eq, kroneckerOfNatural_eq a u s residue hr _ hodd, jacobiSign_eq, signedJacobi]
  have hneg (x : ℤ) : Nat.beq (Int.toNat (Int.neg x)) 0 = true ↔ ¬ x < 0 := by
    rw [Nat.beq_eq]; show Int.toNat (-x) = 0 ↔ _; omega
  have : (Bool.and (Bool.not (Nat.beq (Int.toNat (Int.neg n)) 0)) (Bool.not (Nat.beq (Int.toNat (Int.neg a)) 0)) = true) ↔ (a < 0 ∧ n < 0) := by
    have h1 := hneg n; have h2 := hneg a
    cases hb : Nat.beq (Int.toNat (Int.neg n)) 0 <;> cases hc : Nat.beq (Int.toNat (Int.neg a)) 0 <;> simp_all
  simp only [this]; rfl

/-- Mathlib's Legendre symbol, with the proof that `q` is prime as an argument. -/
def legendre (q : ℕ) (h : Nat.Prime q) (a : ℤ) : ℤ := @legendreSym q ⟨h⟩ a
def negativeLegendre (q : ℕ) (h : Nat.Prime q) (a : ℤ) : ℤ := (if a < 0 then -1 else 1) * legendre q h a
theorem legendre_eq (a : ℤ) (q : ℕ) (h : Nat.Prime q) : signedJacobi a (Int.ofNat q) = legendre q h a := by
  have : ¬ (Int.ofNat q < 0) := by have : Int.ofNat q = (q : ℤ) := rfl
                                   omega
  rw [signedJacobi, legendre, @jacobiSym.legendreSym.to_jacobiSym q ⟨h⟩]; simp only [this, and_false, ite_false, one_mul]; rfl
theorem negativeLegendre_eq (a : ℤ) (q : ℕ) (h : Nat.Prime q) : signedJacobi a (Int.neg (Int.ofNat q)) = negativeLegendre q h a := by
  have hq := h.pos
  have h1 : Int.neg (Int.ofNat q) = -(q : ℤ) := rfl
  have h2 : -(q : ℤ) < 0 := by omega
  rw [signedJacobi, negativeLegendre, legendre, @jacobiSym.legendreSym.to_jacobiSym q ⟨h⟩, h1]
  simp only [h2, and_true, Int.natAbs_neg, Int.natAbs_natCast]
theorem odd_neg (x : ℤ) (h : Odd x) : Odd (Int.neg x) := Odd.neg (α := ℤ) h

end TypeTheory
