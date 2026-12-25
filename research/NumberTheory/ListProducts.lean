/- TypeTheory's NumberCompose, Multinomial, NumberExpand and FactorialPower at rational numbers, transcribed, and what they
are in Mathlib's terms. -/
import Mathlib.Data.Nat.Choose.Multinomial
import Factorizations

namespace TypeTheory

noncomputable def reversed (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun x _ r => appended r x) l
theorem reversed_eq (l : List ℕ) : reversed l = l.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih => show appended (reversed l) a = _; rw [appended_eq, ih, List.reverse_cons]

/- === NumberCompose === -/
noncomputable def composeReversed (c : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun c _ next units => List.rec (motive := fun _ => ℕ) 0 (fun u others _ => c * u + next others) units) c
/-- The sum of products of coefficients and units; where one list is longer, its first numbers are left out. -/
def composed (c u : List ℕ) : ℕ := (List.zipWith (· * ·) c.reverse u.reverse).sum
theorem composeReversed_eq (c : List ℕ) : ∀ u, composeReversed c u = (List.zipWith (· * ·) c u).sum := by
  induction c with
  | nil => intro u; cases u <;> rfl
  | cons c l ih =>
    intro u
    cases u with
    | nil => rfl
    | cons u v => show c * u + composeReversed l v = _; rw [ih, List.zipWith_cons_cons, List.sum_cons]
theorem composed_eq (c u : List ℕ) : composeReversed (reversed c) (reversed u) = composed c u := by
  rw [composeReversed_eq, reversed_eq, reversed_eq, composed]

/- === Multinomial === -/
/-- Mathlib's multinomial coefficient of the numbers in a list. -/
def multinomialOf (l : List ℕ) : ℕ := Nat.multinomial Finset.univ fun i : Fin l.length => l.get i
theorem multinomialOf_nil : 1 = multinomialOf [] := by simp [multinomialOf]
theorem multinomialOf_spec (l : List ℕ) : (l.map Nat.factorial).prod * multinomialOf l = Nat.factorial l.sum := by
  have h := Nat.multinomial_spec Finset.univ fun i : Fin l.length => l.get i
  have h1 : ∏ i : Fin l.length, Nat.factorial (l.get i) = (l.map Nat.factorial).prod := by
    rw [← List.prod_ofFn, ← Function.comp_def Nat.factorial, ← List.map_ofFn, List.ofFn_get]
  have h2 : ∑ i : Fin l.length, l.get i = l.sum := by rw [← List.sum_ofFn, List.ofFn_get]
  rw [h1, h2] at h; exact h
theorem multinomialOf_cons (n : ℕ) (l : List ℕ) : Nat.choose (n + total l) n * multinomialOf l = multinomialOf (n :: l) := by
  have h1 := multinomialOf_spec l
  have h2 := multinomialOf_spec (n :: l)
  have h3 := Nat.add_choose_mul_factorial_mul_factorial n l.sum
  have pos : 0 < Nat.factorial n * (l.map Nat.factorial).prod :=
    Nat.mul_pos (Nat.factorial_pos n) (List.prod_pos fun a ha => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact Nat.factorial_pos b)
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [List.map_cons, List.prod_cons, List.sum_cons] at h2
  rw [h2, total_eq, ← h3, ← h1, Nat.choose_symm_add]; ring

/- === NumberExpand === -/
noncomputable def expandFrom (t b n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun e => [mod n (b ^ e)])
    (fun _ next e => Nat.sub (mod n (b ^ e)) (mod n (b ^ Nat.sub e 1)) :: next (Nat.sub e 1)) t
def places (n b : ℕ) : ℕ := if n = 0 then 1 else digitsLength n b
theorem places_zero (n b : ℕ) (h : n = 0) : 1 = places n b := (ite_eq_left h).symm
theorem places_positive (n b : ℕ) (h : ¬ n = 0) : digitsLength n b = places n b := (ite_eq_right h).symm
/-- The value in n of its digit number j from the left, and 0 behind the last digit. -/
def digitValue (n b j : ℕ) : ℕ := if j < places n b then digit n (places n b - 1 - j) b * b ^ (places n b - 1 - j) else 0
/-- The values of the first l - 1 digits, and what is left of n. -/
def expandedTo (n b l : ℕ) : List ℕ := (List.range (l - 1)).map (digitValue n b) ++ [n % b ^ (places n b - (l - 1))]
/-- The values of all digits. -/
def expanded (n b : ℕ) : List ℕ := (List.range (places n b)).map (digitValue n b)
theorem expandFrom_eq (b n t : ℕ) : ∀ e, expandFrom t b n e = (List.range t).map (fun j => n % b ^ (e - j) - n % b ^ (e - (j + 1))) ++ [n % b ^ (e - t)] := by
  induction t with
  | zero => intro e; show [mod n (b ^ e)] = _; rw [mod_eq]; rfl
  | succ t ih =>
    intro e
    show Nat.sub (mod n (b ^ e)) (mod n (b ^ Nat.sub e 1)) :: expandFrom t b n (e - 1) = _
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, mod_eq, mod_eq]
    congr 1
    congr 1
    · refine List.map_congr_left fun j _ => ?_
      show _ = n % b ^ (e - (j + 1)) - n % b ^ (e - (j + 1 + 1))
      rw [show e - 1 - j = e - (j + 1) by omega, show e - 1 - (j + 1) = e - (j + 1 + 1) by omega]
    · rw [show e - 1 - t = e - (t + 1) by omega]
theorem digitValue_eq (n b j : ℕ) (hb : 2 ≤ b) : n % b ^ (places n b - j) - n % b ^ (places n b - (j + 1)) = digitValue n b j := by
  rw [digitValue]
  by_cases h : j < places n b
  · rw [ite_eq_left h, show places n b - j = (places n b - 1 - j) + 1 by omega, show places n b - (j + 1) = places n b - 1 - j by omega,
      Nat.mod_pow_succ, digit, Nat.getD_digits _ _ hb, Nat.add_sub_cancel_left, Nat.mul_comm]
  · rw [ite_eq_right h, show places n b - j = 0 by omega, show places n b - (j + 1) = 0 by omega, Nat.sub_self]
theorem expandedTo_eq (n b l : ℕ) (hb : Nat.le 2 b) : expandFrom (Nat.sub l 1) b n (places n b) = expandedTo n b l := by
  rw [expandFrom_eq, expandedTo]
  congr 1
  exact List.map_congr_left fun j _ => digitValue_eq n b j hb
theorem expanded_eq (n b : ℕ) (hb : Nat.le 2 b) : expandedTo n b (places n b) = expanded n b := by
  have hb' : 2 ≤ b := hb
  have hp : 0 < places n b := by
    rw [places]; split_ifs with h
    · exact Nat.one_pos
    · rw [digitsLength]; exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr h)
  obtain ⟨p, e⟩ : ∃ p, places n b = p + 1 := ⟨places n b - 1, by omega⟩
  rw [expandedTo, expanded]
  conv_rhs => rw [e, List.range_succ, List.map_append, List.map_singleton]
  rw [e, Nat.add_sub_cancel]
  congr 2
  rw [digitValue, ite_eq_left (by omega), e, digit, Nat.getD_digits _ _ hb', show p + 1 - 1 - p = 0 by omega, show p + 1 - p = 1 by omega]
  simp

/- === FactorialPower at rational numbers === -/
def rationalRising (x : ℚ) (k : ℕ) (h s : ℚ) : ℚ := ∏ j ∈ Finset.range k, (x + s * (j : ℚ) * h)
/-- For k ≥ 0 the product of x - j h for j < k, and for k < 0 the inverse of that of x + j h for 1 ≤ j ≤ -k; Lean's inverse of 0 is 0. -/
def rationalFactorialPower (x : ℚ) (k : ℤ) (h : ℚ) : ℚ :=
  if 0 ≤ k then ∏ j ∈ Finset.range k.natAbs, (x - (j : ℚ) * h) else (∏ j ∈ Finset.Icc 1 k.natAbs, (x + (j : ℚ) * h))⁻¹
theorem rationalRising_zero (x h s : ℚ) : Rat.ofInt (Int.ofNat 1) = rationalRising x 0 h s := by
  rw [rationalRising, Finset.range_zero, Finset.prod_empty]; rfl
theorem rationalRising_succ (x : ℚ) (k : ℕ) (h s : ℚ) :
    Rat.mul (rationalRising x k h s) (Rat.add x (Rat.mul (Rat.mul s (Rat.ofInt (Int.ofNat k))) h)) = rationalRising x (k + 1) h s := by
  rw [rationalRising, rationalRising, Finset.prod_range_succ]; rfl
theorem rationalFactorialPower_nonnegative (x : ℚ) (k : ℤ) (h : ℚ) (hk : Int.le (Int.ofNat 0) k) :
    rationalRising x k.natAbs h (Rat.neg (Rat.ofInt (Int.ofNat 1))) = rationalFactorialPower x k h := by
  rw [rationalFactorialPower, ite_eq_left (show 0 ≤ k from hk), rationalRising]
  refine Finset.prod_congr rfl fun j _ => ?_
  show x + -((1 : ℤ) : ℚ) * _ * _ = _
  push_cast; ring
theorem rationalFactorialPower_negative (x : ℚ) (k : ℤ) (h : ℚ) (hk : ¬ Int.le (Int.ofNat 0) k) :
    Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (rationalRising (Rat.add x h) k.natAbs h (Rat.ofInt (Int.ofNat 1)))) = rationalFactorialPower x k h := by
  rw [rationalFactorialPower, ite_eq_right (show ¬ 0 ≤ k from hk)]
  show ((1 : ℤ) : ℚ) * (rationalRising (x + h) k.natAbs h ((1 : ℤ) : ℚ))⁻¹ = _
  rw [Int.cast_one, one_mul, rationalRising, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast; ring

end TypeTheory
