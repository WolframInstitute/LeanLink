/- EulerE: n! times the coefficients of 2 / (exp X + exp (-X)). TypeTheory takes them from Entringer's triangle, whose rows are the
partial sums of the row before, backwards. With signs the triangle is a table of differences. -/
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Sum
import DigitFunctions

namespace TypeTheory
open PowerSeries

noncomputable def partialSums (l : List ℕ) : ℕ → List ℕ := List.rec (motive := fun _ => ℕ → List ℕ) (fun s => [s]) (fun x _ c s => s :: c (s + x)) l
noncomputable def turned (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun a _ r => appended r a) l
noncomputable def entringerRow (n : ℕ) : List ℕ := Nat.rec (motive := fun _ => List ℕ) [1] (fun _ r => partialSums (turned r) 0) n
noncomputable def totalOf (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ r => a + r) l
theorem turned_eq (l : List ℕ) : turned l = l.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih => show appended (turned l) a = _; rw [appended_eq, ih, List.reverse_cons]
theorem totalOf_eq (l : List ℕ) : totalOf l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => show a + totalOf l = _; rw [ih, List.sum_cons]
theorem partialSums_eq (l : List ℕ) : ∀ s, partialSums l s = (List.range (l.length + 1)).map fun k => s + (l.take k).sum := by
  induction l with
  | nil => intro s; simp [partialSums]
  | cons x l ih =>
    intro s
    show s :: partialSums l (s + x) = _
    rw [ih, List.length_cons, List.range_succ_eq_map (n := l.length + 1), List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp) (List.map_congr_left fun k _ => ?_)
    simp [Nat.add_assoc]
theorem range_sum (f : ℕ → ℕ) (k : ℕ) : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ, List.map_singleton, List.sum_singleton]
/-- Entringer's numbers. -/
def entringer : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ i ∈ Finset.range k, entringer n (n - i)
theorem entringerRow_eq (n : ℕ) : entringerRow n = (List.range (n + 1)).map (entringer n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show partialSums (turned (entringerRow n)) 0 = _
    rw [ih, turned_eq, partialSums_eq, List.length_reverse, List.length_map, List.length_range]
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    rw [Nat.zero_add, entringer]
    have : (((List.range (n + 1)).map (entringer n)).reverse).take k = (List.range k).map fun i => entringer n (n - i) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      simp at h1 h2 ⊢
    rw [this, range_sum]
theorem entringer_succ (n k : ℕ) : entringer (n + 1) (k + 1) = entringer (n + 1) k + entringer n (n - k) := by
  rw [entringer, entringer, Finset.sum_range_succ]
theorem entringer_total (n : ℕ) : totalOf (entringerRow n) = entringer (n + 1) (n + 1) := by
  rw [totalOf_eq, entringerRow_eq, entringer, ← Finset.sum_range_reflect]
  have : ∀ i ∈ Finset.range (n + 1), entringer n (n - (n + 1 - 1 - i)) = entringer n i := fun i hi => by
    have := Finset.mem_range.mp hi; congr 1; omega
  rw [Finset.sum_congr rfl this, range_sum]

/-- The numbers with signs, by the distance to both ends of a row; the rows alternate in direction. -/
def seidel (i j : ℕ) : ℤ := (-1) ^ ((i + j + 1) / 2) * (if (i + j) % 2 = 0 then entringer (i + j) j else entringer (i + j) i : ℕ)
theorem seidel_difference (i j : ℕ) : seidel i (j + 1) = seidel (i + 1) j + seidel i j := by
  have a := entringer_succ (i + j)
  rcases Nat.mod_two_eq_zero_or_one (i + j) with h | h
  · obtain ⟨m, hm⟩ : ∃ m, i + j = 2 * m := ⟨(i + j) / 2, by omega⟩
    have a := a i
    rw [show i + j - i = j by omega] at a
    rw [seidel, seidel, seidel, show i + (j + 1) = i + j + 1 by ring, show i + 1 + j = i + j + 1 by ring, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, a,
      show (i + j + 1 + 1) / 2 = m + 1 by omega, show (i + j + 1) / 2 = m by omega]
    push_cast; ring
  · obtain ⟨m, hm⟩ : ∃ m, i + j = 2 * m + 1 := ⟨(i + j) / 2, by omega⟩
    have a := a j
    rw [show i + j - j = i by omega] at a
    rw [seidel, seidel, seidel, show i + (j + 1) = i + j + 1 by ring, show i + 1 + j = i + j + 1 by ring, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), a,
      show (i + j + 1 + 1) / 2 = m + 1 by omega, show (i + j + 1) / 2 = m + 1 by omega]
    push_cast; ring
theorem seidel_binomial (j : ℕ) : ∀ i, seidel i j = ∑ p ∈ Finset.antidiagonal j, (j.choose p.1 : ℤ) * seidel (i + p.1) 0 := by
  induction j with
  | zero => intro i; simp
  | succ j ih =>
    intro i
    have h := Finset.sum_antidiagonal_choose_succ_mul (fun a _ => seidel (i + a) 0) j
    rw [seidel_difference, ih, ih, h, add_comm]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun p hp => ?_)
    rw [show i + 1 + p.1 = i + (p.1 + 1) by ring, Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm]
theorem entringer_first (n : ℕ) (h : n ≠ 0) : entringer n 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; simp [entringer]
theorem seidel_left (n : ℕ) (h : n % 2 = 0) : seidel n 0 = if n = 0 then 1 else 0 := by
  split_ifs with h0
  · subst h0; simp [seidel, entringer]
  · simp [seidel, h, entringer_first n h0]
theorem seidel_right (n : ℕ) (h : n % 2 = 1) : seidel 0 n = 0 := by
  simp [seidel, h, entringer_first n (by omega)]

noncomputable def edge : ℚ⟦X⟧ := .mk fun n => (seidel n 0 : ℚ) / n.factorial
noncomputable def secants : ℚ⟦X⟧ := .mk fun n => (seidel 0 n : ℚ) / n.factorial
theorem secants_eq : secants = edge * exp ℚ := by
  ext n
  rw [secants, coeff_mk, seidel_binomial, coeff_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [edge, coeff_mk, coeff_exp, Nat.zero_add, ← h, Nat.choose_symm_add, Nat.add_choose, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial_add _ _) (by positivity)]
  have h1 : ((p.1 + p.2).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (p.1.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (p.2.factorial : ℚ) ≠ 0 := by positivity
  push_cast; simp; field_simp
theorem neg_coeff (f : ℚ⟦X⟧) (n : ℕ) : coeff n (evalNegHom f) = (-1) ^ n * coeff n f := by rw [evalNegHom, coeff_rescale]
theorem secants_even : evalNegHom secants = secants := by
  ext n
  rw [neg_coeff]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [secants, coeff_mk, seidel_right n h]; simp
theorem edge_odd : edge + evalNegHom edge = 2 := by
  ext n
  rw [map_add, neg_coeff, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat _ 2).symm, coeff_C]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, edge, coeff_mk, seidel_left n h]
    split_ifs with h0
    · subst h0; norm_num
    · simp
  · rw [(Nat.odd_iff.mpr h).neg_one_pow, ite_eq_right (by omega)]; ring
theorem secants_mul : secants * (exp ℚ + evalNegHom (exp ℚ)) = 2 := by
  have h := exp_mul_exp_neg_eq_one (A := ℚ)
  have h1 : secants * evalNegHom (exp ℚ) = edge := by rw [secants_eq, mul_assoc, h, mul_one]
  have h2 : secants * exp ℚ = evalNegHom edge := by
    rw [← secants_even, secants_eq, map_mul, mul_assoc, mul_comm (evalNegHom (exp ℚ)), h, mul_one]
  rw [mul_add, h1, h2, add_comm, edge_odd]
/-- Euler's numbers, by their generating function 2 / (exp X + exp (-X)). -/
noncomputable def eulerNumber (n : ℕ) : ℚ := n.factorial * coeff n (2 * (exp ℚ + evalNegHom (exp ℚ))⁻¹)
theorem eulerNumber_seidel (n : ℕ) : eulerNumber n = seidel 0 n := by
  have h0 : constantCoeff (exp ℚ + evalNegHom (exp ℚ)) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_add, neg_coeff, coeff_exp]; norm_num
  have : 2 * (exp ℚ + evalNegHom (exp ℚ))⁻¹ = secants := by rw [← secants_mul, mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one]
  rw [eulerNumber, this, secants, coeff_mk]
  field_simp

/- === TypeTheory's cases === -/
noncomputable def zigzag (n : ℕ) : ℕ := if n = 0 then 1 else entringer n n
theorem zigzag_zero (n : ℕ) (h : n = 0) : 1 = zigzag n := (ite_eq_left h).symm
theorem zigzag_positive (n : ℕ) (h : ¬ n = 0) : totalOf (entringerRow (Nat.sub n 1)) = zigzag n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [zigzag, ite_eq_right h]; exact entringer_total m
theorem zigzag_eq (n : ℕ) : zigzag n = entringer n n := by
  rw [zigzag]; split_ifs with h
  · subst h; rfl
  · rfl
theorem ofInt_cast (a : ℤ) : Rat.ofInt a = (a : ℚ) := rfl
/-- The same number as an integer. -/
noncomputable def eulerInteger (n : ℕ) : ℤ := ⌊eulerNumber n⌋
theorem eulerInteger_seidel (n : ℕ) : eulerInteger n = seidel 0 n := by rw [eulerInteger, eulerNumber_seidel, Int.floor_intCast]
/-- Euler's numbers are integers. -/
theorem eulerInteger_number (n : ℕ) : Rat.ofInt (eulerInteger n) = eulerNumber n := by rw [eulerInteger_seidel, eulerNumber_seidel, ofInt_cast]
theorem euler_odd (n : ℕ) (h : mod n 2 = 1) : Int.ofNat 0 = eulerInteger n := by
  rw [mod_eq] at h; rw [eulerInteger_seidel, seidel_right n h]; rfl
theorem euler_plus (n : ℕ) (h : ¬ mod n 2 = 1) (g : mod n 4 = 0) : Int.ofNat (zigzag n) = eulerInteger n := by
  rw [mod_eq] at h g
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  rw [eulerInteger_seidel, seidel, Nat.zero_add, ite_eq_left (by omega), show (4 * m + 1) / 2 = 2 * m by omega, pow_mul, zigzag_eq]; simp
theorem euler_minus (n : ℕ) (h : ¬ mod n 2 = 1) (g : ¬ mod n 4 = 0) : Int.neg (Int.ofNat (zigzag n)) = eulerInteger n := by
  rw [mod_eq] at h g
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
  rw [eulerInteger_seidel, seidel, Nat.zero_add, ite_eq_left (by omega), show (4 * m + 2 + 1) / 2 = 2 * m + 1 by omega, _root_.pow_succ, pow_mul, zigzag_eq,
    show ∀ a : ℤ, Int.neg a = -a from fun _ => rfl]; simp

end TypeTheory
