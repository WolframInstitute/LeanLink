/- TypeTheory's functions of digits and of divisors, many of them lists, transcribed, and Mathlib's. Mathlib's Nat.digits
gives the lowest digit first, and none of 0. -/
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Sort
import IntegerCounting

namespace TypeTheory

noncomputable def digitsFrom (t b : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ ds => ds) (fun _ step m ds => step (quotient m b) (mod m b :: ds)) t
noncomputable def reversedFrom (t b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ r => r) (fun _ step m r => step (quotient m b) (r * b + mod m b)) t
noncomputable def total (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x _ s => x + s) l
theorem total_eq (l : List ℕ) : total l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.sum_cons, ← ih]; rfl

/-- The digits of n in base b, the highest first; 0 has the digit 0. -/
def digits (n b : ℕ) : List ℕ := if n = 0 then [0] else (Nat.digits b n).reverse
/-- The lowest l digits, with zeros in front where n has fewer. -/
def paddedDigits (n b l : ℕ) : List ℕ := ((List.range l).map fun i => (Nat.digits b n).getD i 0).reverse

theorem digitsFrom_eq (b : ℕ) (hb : 2 ≤ b) (t : ℕ) : ∀ m ds, digitsFrom t b m ds = paddedDigits m b t ++ ds := by
  induction t with
  | zero => intro m ds; rfl
  | succ t ih =>
    intro m ds
    show digitsFrom t b (quotient m b) (mod m b :: ds) = _
    rw [ih, quotient_eq, mod_eq, paddedDigits, paddedDigits, List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.append_assoc, List.map_map]
    simp only [Nat.getD_digits _ _ hb]
    have e : ((fun i => m / b ^ i % b) ∘ Nat.succ) = fun i => m / b / b ^ i % b := by
      funext i; show m / b ^ (i + 1) % b = _; rw [Nat.div_div_eq_div_mul, _root_.pow_succ']
    rw [e]; simp
theorem padded_length (m b : ℕ) : paddedDigits m b (Nat.digits b m).length = (Nat.digits b m).reverse := by
  rw [paddedDigits]; congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]
theorem paddedDigits_eq (n b l : ℕ) (hb : Nat.le 2 b) : digitsFrom l b n [] = paddedDigits n b l := by rw [digitsFrom_eq b hb, List.append_nil]
theorem digits_zero (n b : ℕ) (h : n = 0) : [0] = digits n b := by rw [digits, ite_eq_left h]
theorem digits_positive (n b : ℕ) (hb : Nat.le 2 b) (h : ¬ n = 0) : digitsFrom (lengthWithin n b n) b n [] = digits n b := by
  rw [paddedDigits_eq n b _ hb, integerLength_eq n b hb, digitsLength, padded_length, digits, ite_eq_right h]
def digitSum (n b : ℕ) : ℕ := (Nat.digits b n).sum
theorem digitSum_eq (n b : ℕ) : total (digits n b) = digitSum n b := by
  rw [total_eq, digits, digitSum]
  by_cases h : n = 0
  · subst h; simp
  · rw [ite_eq_right h, List.sum_reverse]
/-- The digit at b ^ k. -/
def digit (n k b : ℕ) : ℕ := (Nat.digits b n).getD k 0
theorem digit_eq (n k b : ℕ) (hb : Nat.le 2 b) : mod (quotient n (b ^ k)) b = digit n k b := by
  rw [mod_eq, quotient_eq, digit, Nat.getD_digits _ _ hb]

/- === the number with given digits === -/
noncomputable def valueFrom (b : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun v => v) (fun d _ next v => next (v * b + d)) l
/-- The number with the digits l, the highest first. -/
def fromDigits (l : List ℕ) (b : ℕ) : ℕ := Nat.ofDigits b l.reverse
theorem valueFrom_eq (b : ℕ) (l : List ℕ) : ∀ v, valueFrom b l v = v * b ^ l.length + fromDigits l b := by
  induction l with
  | nil => intro v; show v = v * 1 + 0; omega
  | cons d l ih =>
    intro v
    show valueFrom b l (v * b + d) = _
    rw [ih, fromDigits, fromDigits, List.reverse_cons, Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_singleton, List.length_cons, _root_.pow_succ]; ring
theorem fromDigits_eq (l : List ℕ) (b : ℕ) : valueFrom b l 0 = fromDigits l b := by rw [valueFrom_eq]; omega
theorem reversedFrom_eq (b : ℕ) (hb : 2 ≤ b) (t : ℕ) : ∀ m r, reversedFrom t b m r = r * b ^ t + Nat.ofDigits b (paddedDigits m b t) := by
  induction t with
  | zero => intro m r; show r = r * 1 + 0; omega
  | succ t ih =>
    intro m r
    show reversedFrom t b (quotient m b) (r * b + mod m b) = _
    have h : paddedDigits m b (t + 1) = paddedDigits (quotient m b) b t ++ [mod m b] := by
      rw [← digitsFrom_eq b hb, ← List.append_nil (paddedDigits m b (t + 1)), ← digitsFrom_eq b hb]; rfl
    have hl : (paddedDigits (quotient m b) b t).length = t := by simp [paddedDigits]
    rw [ih, h, Nat.ofDigits_append, hl, Nat.ofDigits_singleton, _root_.pow_succ]; ring
/-- The number with the digits of n in the other order, and with the lowest l digits. -/
def reverseDigits (n b : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse
def reversePadded (n b l : ℕ) : ℕ := Nat.ofDigits b (paddedDigits n b l)
theorem reversePadded_eq (n b l : ℕ) (hb : Nat.le 2 b) : reversedFrom l b n 0 = reversePadded n b l := by
  rw [reversedFrom_eq b hb, reversePadded]; omega
theorem reverseDigits_eq (n b : ℕ) (hb : Nat.le 2 b) : reversedFrom (lengthWithin n b n) b n 0 = reverseDigits n b := by
  rw [reversePadded_eq n b _ hb, integerLength_eq n b hb, digitsLength, reversePadded, padded_length, reverseDigits]

/- === counts of digits === -/
noncomputable def countFrom (b d t : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ count m => count (quotient m b) + Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (mod m b) d)) t
noncomputable def digitCountOf (n b d : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (countFrom b d (lengthWithin n b n) n) (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq d 0)) (Nat.beq n 0)
def digitCount (n b d : ℕ) : ℕ := (digits n b).count d
theorem countFrom_eq (b d : ℕ) (hb : 2 ≤ b) (t : ℕ) : ∀ m, countFrom b d t m = (paddedDigits m b t).count d := by
  induction t with
  | zero => intro m; rfl
  | succ t ih =>
    intro m
    have h : paddedDigits m b (t + 1) = paddedDigits (quotient m b) b t ++ [mod m b] := by
      rw [← digitsFrom_eq b hb, ← List.append_nil (paddedDigits m b (t + 1)), ← digitsFrom_eq b hb]; rfl
    have e : countFrom b d (t + 1) m = countFrom b d t (quotient m b) + if mod m b = d then 1 else 0 :=
      congrArg (countFrom b d t (quotient m b) + ·) (beq_rec ..)
    rw [e, ih, h, List.count_append, List.count_singleton]; simp
theorem digitCount_eq (n b d : ℕ) (hb : Nat.le 2 b) : digitCountOf n b d = digitCount n b d := by
  have e : digitCountOf n b d = if n = 0 then (if d = 0 then 1 else 0) else countFrom b d (lengthWithin n b n) n := (beq_rec ..).trans (by rw [beq_rec])
  rw [e, digitCount, digits]
  by_cases h : n = 0
  · rw [ite_eq_left h, ite_eq_left h, List.count_singleton]
    by_cases hd : d = 0
    · subst hd; rfl
    · rw [ite_eq_right hd, ite_eq_right (by simpa using fun g => hd g.symm)]
  · rw [ite_eq_right h, ite_eq_right h, countFrom_eq b d hb, integerLength_eq n b hb, digitsLength, padded_length]
noncomputable def digitCountsFrom (n b t : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [digitCountOf n b 0] (fun j counts => digitCountOf n b (Nat.sub b (j + 1)) :: counts) t
/-- How often the digits 1, 2, ..., b - 1 and 0 occur. -/
def digitCounts (n b : ℕ) : List ℕ := ((List.range (b - 1)).map fun i => digitCount n b (i + 1)) ++ [digitCount n b 0]
theorem digitCounts_eq (n b : ℕ) (hb : Nat.le 2 b) : digitCountsFrom n b (Nat.sub b 1) = digitCounts n b := by
  have h : ∀ t, t ≤ b - 1 → digitCountsFrom n b t = ((List.range t).map fun i => digitCount n b (b - 1 - t + i + 1)) ++ [digitCount n b 0] := by
    intro t
    induction t with
    | zero => intro _; show [digitCountOf n b 0] = _; rw [digitCount_eq n b 0 hb]; rfl
    | succ t ih =>
      intro ht
      show digitCountOf n b (b - (t + 1)) :: digitCountsFrom n b t = _
      rw [ih (by omega), digitCount_eq n b _ hb, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      congr 1
      · congr 1; omega
      · congr 1
        refine List.map_congr_left fun i hi => ?_
        show _ = digitCount n b (b - 1 - (t + 1) + (i + 1) + 1)
        congr 1; omega
  show digitCountsFrom n b (b - 1) = _
  rw [h _ le_rfl, digitCounts]; simp

/-- The parity of the binary digits 1 of n, and the sign by the parity of the adjacent pairs of them. -/
def thueMorse (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2
theorem count_one (n : ℕ) : digitCount n 2 1 = (Nat.digits 2 n).count 1 := by
  rw [digitCount, digits]
  by_cases h : n = 0
  · subst h; rfl
  · rw [ite_eq_right h, List.count_reverse]
theorem thueMorse_eq (n : ℕ) : mod (digitCount n 2 1) 2 = thueMorse n := by rw [mod_eq, count_one]; rfl
def rudinShapiro (n : ℕ) : ℤ := (-1) ^ (Nat.digits 2 (n &&& n / 2)).count 1
theorem rudin_even (n : ℕ) (h : mod (digitCount (Nat.land n (quotient n 2)) 2 1) 2 = 0) : Int.ofNat 1 = rudinShapiro n := by
  have e := sign_even _ h
  rw [count_one, quotient_eq] at e; exact e.symm
theorem rudin_odd (n : ℕ) (h : ¬ mod (digitCount (Nat.land n (quotient n 2)) 2 1) 2 = 0) : Int.neg (Int.ofNat 1) = rudinShapiro n := by
  have e := sign_odd _ ((mod_two _).resolve_left h)
  rw [count_one, quotient_eq] at e; exact e.symm

/- === divisors === -/
/-- The divisors of n in increasing order. -/
def divisors (n : ℕ) : List ℕ := (Nat.divisors n).sort (· ≤ ·)
def divisorsTo (n m : ℕ) : List ℕ := ((List.range m).map (· + 1)).filter (· ∣ n)
theorem divisorsTo_zero (n : ℕ) : [] = divisorsTo n 0 := rfl
noncomputable def appended (l : List ℕ) (x : ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [x] (fun a _ r => a :: r) l
theorem appended_eq (l : List ℕ) (x : ℕ) : appended l x = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, ← ih]; rfl
theorem divisorsTo_yes (n d : ℕ) (h : mod n (d + 1) = 0) : appended (divisorsTo n d) (d + 1) = divisorsTo n (d + 1) := by
  rw [appended_eq]
  have h := (divisible_iff _ _).mp h
  simp [divisorsTo, List.range_succ, h]
theorem divisorsTo_no (n d : ℕ) (h : ¬ mod n (d + 1) = 0) : divisorsTo n d = divisorsTo n (d + 1) := by
  have h : ¬ d + 1 ∣ n := fun g => h ((divisible_iff n (d + 1)).mpr g)
  simp [divisorsTo, List.range_succ, h]
theorem divisorsTo_eq (n : ℕ) : divisorsTo n n = divisors n := by
  have hs : (divisorsTo n n).Pairwise (· < ·) := (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.succ_lt_succ h)).filter _
  have hf : (divisorsTo n n).toFinset = Nat.divisors n := by
    ext d
    simp only [divisorsTo, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, h0⟩
      have h1 := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero h0)
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h
      exact ⟨⟨d - 1, by omega, by omega⟩, h⟩
  rw [divisors, ← hf]
  exact ((List.toFinset_sort (· ≤ ·) (hs.imp Nat.ne_of_lt)).mpr (hs.imp Nat.le_of_lt)).symm

def divisorTotal (n : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ := ((divisorsTo n m).map f).sum
def integerDivisorTotal (n : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℤ := ((divisorsTo n m).map f).sum
def divisorSumOf (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ d ∈ Nat.divisors n, f d
def integerDivisorSumOf (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ d ∈ Nat.divisors n, f d
theorem divisorTotal_yes (n : ℕ) (f : ℕ → ℕ) (d : ℕ) (h : mod n (d + 1) = 0) : divisorTotal n f d + f (d + 1) = divisorTotal n f (d + 1) := by
  rw [divisorTotal, divisorTotal, ← divisorsTo_yes n d h, appended_eq]; simp
theorem divisorTotal_no (n : ℕ) (f : ℕ → ℕ) (d : ℕ) (h : ¬ mod n (d + 1) = 0) : divisorTotal n f d = divisorTotal n f (d + 1) := by
  rw [divisorTotal, divisorTotal, ← divisorsTo_no n d h]
theorem integerDivisorTotal_yes (n : ℕ) (f : ℕ → ℤ) (d : ℕ) (h : mod n (d + 1) = 0) :
    Int.add (integerDivisorTotal n f d) (f (d + 1)) = integerDivisorTotal n f (d + 1) := by
  rw [integerDivisorTotal, integerDivisorTotal, ← divisorsTo_yes n d h, appended_eq]; simp
theorem integerDivisorTotal_no (n : ℕ) (f : ℕ → ℤ) (d : ℕ) (h : ¬ mod n (d + 1) = 0) : integerDivisorTotal n f d = integerDivisorTotal n f (d + 1) := by
  rw [integerDivisorTotal, integerDivisorTotal, ← divisorsTo_no n d h]
theorem divisors_sum {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) : ((divisorsTo n n).map f).sum = ∑ d ∈ Nat.divisors n, f d := by
  rw [divisorsTo_eq, divisors, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
theorem divisorTotal_eq (n : ℕ) (f : ℕ → ℕ) : divisorTotal n f n = divisorSumOf n f := divisors_sum n f
theorem integerDivisorTotal_eq (n : ℕ) (f : ℕ → ℤ) : integerDivisorTotal n f n = integerDivisorSumOf n f := divisors_sum n f

/-- The quotient and the remainder. -/
def quotientRemainder (m n : ℕ) : List ℕ := [m / n, m % n]
theorem quotientRemainder_eq (m n : ℕ) : [quotient m n, mod m n] = quotientRemainder m n := by rw [quotient_eq, mod_eq]; rfl

theorem two_le_two : Nat.le 2 2 := Nat.le_refl 2
theorem two_le_ten : Nat.le 2 10 := show 2 ≤ 10 by decide

end TypeTheory
