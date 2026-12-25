/- NumberExpand, NumberCompose and Multinomial of integers, and ExtendedGCD, transcribed from TypeTheory. -/
import Mathlib.Data.Int.GCD
import SquareSums

namespace TypeTheory

/- === NumberExpand === -/
def signedTerm (x : ℤ) (t : ℕ) : ℤ := if x < 0 then -(t : ℤ) else t
/-- The numbers of a list with the sign of x. -/
def signedList (x : ℤ) (l : List ℕ) : List ℤ := l.map (signedTerm x)
theorem signedTerm_negative (x : ℤ) (t : ℕ) (h : less x (Int.ofNat 0)) : Int.neg (Int.ofNat t) = signedTerm x t := (ite_eq_left (show x < 0 from h)).symm
theorem signedTerm_nonnegative (x : ℤ) (t : ℕ) (h : ¬ less x (Int.ofNat 0)) : Int.ofNat t = signedTerm x t := (ite_eq_right (show ¬ x < 0 from h)).symm
theorem signedList_nil (x : ℤ) : [] = signedList x [] := rfl
theorem signedList_cons (x : ℤ) (t : ℕ) (l : List ℕ) : signedTerm x t :: signedList x l = signedList x (t :: l) := rfl

/- === NumberCompose === -/
noncomputable def integerAppended (l : List ℤ) (x : ℤ) : List ℤ := List.rec (motive := fun _ => List ℤ) [x] (fun a _ r => a :: r) l
noncomputable def integerReversed (l : List ℤ) : List ℤ := List.rec (motive := fun _ => List ℤ) [] (fun x _ r => integerAppended r x) l
theorem integerReversed_eq (l : List ℤ) : integerReversed l = l.reverse := by
  have h : ∀ (l : List ℤ) x, integerAppended l x = l ++ [x] := fun l x => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.cons_append, ← ih]; rfl
  induction l with
  | nil => rfl
  | cons a l ih => show integerAppended (integerReversed l) a = _; rw [h, ih, List.reverse_cons]
noncomputable def integerComposeReversed (c : List ℤ) : List ℤ → ℤ :=
  List.rec (motive := fun _ => List ℤ → ℤ) (fun _ => Int.ofNat 0)
    (fun c _ next units => List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun u others _ => Int.add (Int.mul c u) (next others)) units) c
/-- The sum of products of coefficients and units; where one list is longer, its first numbers are left out. -/
def integerComposed (c u : List ℤ) : ℤ := (List.zipWith (· * ·) c.reverse u.reverse).sum
theorem integerComposeReversed_eq (c : List ℤ) : ∀ u, integerComposeReversed c u = (List.zipWith (· * ·) c u).sum := by
  induction c with
  | nil => intro u; cases u <;> rfl
  | cons c l ih =>
    intro u
    cases u with
    | nil => rfl
    | cons u v => show c * u + integerComposeReversed l v = _; rw [ih, List.zipWith_cons_cons, List.sum_cons]
theorem integerComposed_eq (c u : List ℤ) : integerComposeReversed (integerReversed c) (integerReversed u) = integerComposed c u := by
  rw [integerComposeReversed_eq, integerReversed_eq, integerReversed_eq, integerComposed]

/- === Multinomial === -/
noncomputable def integerTotal (l : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun x _ s => Int.add x s) l
/-- The product of the binomial coefficients of each number and what follows it. -/
noncomputable def integerMultinomial (l : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat 1) (fun n r p => Int.mul (integerBinomial (Int.add n (integerTotal r)) n) p) l
/-- On natural numbers it is Mathlib's multinomial coefficient. -/
theorem integerMultinomial_natural (l : List ℕ) : integerMultinomial (l.map fun n : ℕ => (n : ℤ)) = (multinomialOf l : ℤ) := by
  have t : ∀ l : List ℕ, integerTotal (l.map fun n : ℕ => (n : ℤ)) = (l.sum : ℤ) := fun l => by
    induction l with
    | nil => rfl
    | cons n l ih => show (n : ℤ) + integerTotal (l.map fun n : ℕ => (n : ℤ)) = _; rw [ih]; push_cast; simp
  induction l with
  | nil => rw [← multinomialOf_nil]; rfl
  | cons n l ih =>
    show integerBinomial ((n : ℤ) + integerTotal (l.map fun n : ℕ => (n : ℤ))) n * integerMultinomial (l.map fun n : ℕ => (n : ℤ)) = _
    rw [ih, t, ← multinomialOf_cons, total_eq, integerBinomial, ite_eq_left (by omega), Int.toNat_natCast, ← Nat.cast_add, Ring.choose_natCast]
    push_cast; rfl

/- === ExtendedGCD === -/
def Bezout (a b : ℕ) (u v : ℤ) : Prop := (a : ℤ) * u + (b : ℤ) * v = (Nat.gcd a b : ℤ)
theorem bezout_zeros (a b : ℕ) (hb : b = 0) (ha : a = 0) : Bezout a b (Int.ofNat 0) (Int.ofNat 0) := by
  subst hb ha; rfl
theorem bezout_zero (a b : ℕ) (hb : b = 0) (_ : ¬ a = 0) : Bezout a b (Int.ofNat 1) (Int.ofNat 0) := by
  subst hb; show (a : ℤ) * 1 + ((0 : ℕ) : ℤ) * 0 = _; rw [Nat.gcd_zero_right]; simp
theorem bezout_step (a b : ℕ) (u v : ℤ) (h : Bezout b (mod a b) u v) : Bezout a b v (Int.add u (Int.mul (Int.neg v) (Int.ofNat (quotient a b)))) := by
  rw [Bezout, mod_eq] at h
  rw [Bezout, quotient_eq, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm, ← h]
  show (a : ℤ) * v + (b : ℤ) * (u + -v * ((a / b : ℕ) : ℤ)) = _
  have e := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod a b)
  push_cast at e ⊢
  linear_combination (-v) * e
theorem bezout_bound (a b f : ℕ) (hb : ¬ b = 0) (h : Nat.le (b + 1) (f + 1)) : Nat.le (mod a b + 1) f := by
  rw [mod_eq]
  have h1 := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have h2 : b + 1 ≤ f + 1 := h
  show a % b + 1 ≤ f; omega
theorem bezout_absurd (b : ℕ) (h : Nat.le (b + 1) 0) : False := Nat.not_succ_le_zero b h
/-- u and v are coefficients of the greatest common divisor of x and y. They are not the only ones. -/
def IntegerBezout (x y u v : ℤ) : Prop := x * u + y * v = (Int.gcd x y : ℤ)
def signedBy (x u : ℤ) : ℤ := if x < 0 then -u else u
theorem signedBy_negative (x u : ℤ) (h : less x (Int.ofNat 0)) : Int.neg u = signedBy x u := (ite_eq_left (show x < 0 from h)).symm
theorem signedBy_nonnegative (x u : ℤ) (h : ¬ less x (Int.ofNat 0)) : u = signedBy x u := (ite_eq_right (show ¬ x < 0 from h)).symm
theorem integerBezout_of (x y u v : ℤ) (h : Bezout x.natAbs y.natAbs u v) : IntegerBezout x y (signedBy x u) (signedBy y v) := by
  have k : ∀ x u : ℤ, x * signedBy x u = (x.natAbs : ℤ) * u := fun x u => by
    rw [signedBy]; split_ifs with h
    · rw [Int.ofNat_natAbs_of_nonpos h.le]; ring
    · rw [Int.natAbs_of_nonneg (not_lt.mp h)]
  rw [IntegerBezout, k, k]; exact h

end TypeTheory
