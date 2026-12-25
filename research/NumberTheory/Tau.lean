/- RamanujanTau is the q-expansion of the discriminant form. TypeTheory computes it from the sums of the 11th and 5th powers of
the divisors: E₁₂ - E₆² is a cusp form of weight 12, so a multiple of the discriminant. -/
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import CountingFunctions
import IntegerFunctions
import PrimeFactors

namespace TypeTheory
open UpperHalfPlane ModularForm EisensteinSeries PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma

noncomputable def tauSeries : PowerSeries ℂ := qExpansion 1 ModularForm.discriminant
/-- The n-th coefficient of Mathlib's discriminant form, an integer by discriminantCoefficient_spec. -/
noncomputable def discriminantCoefficient (n : ℕ) : ℤ := ⌊((qExpansion 1 ModularForm.discriminant).coeff n).re⌋

noncomputable def E₁₂ : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)
/- The values of bernoulli, from its recurrence: `decide +kernel` would have the kernel compute them, which only Lean's does fast. -/
theorem b0 : bernoulli' 0 = 1 := by rw [bernoulli'_def]; norm_num
theorem b1 : bernoulli' 1 = 1 / 2 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0]
theorem b2 : bernoulli' 2 = 1 / 6 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1]
theorem b3 : bernoulli' 3 = 0 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2]
theorem b4 : bernoulli' 4 = -1 / 30 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3]
theorem b5 : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4]
theorem b6 : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5]
theorem b7 : bernoulli' 7 = 0 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6]
theorem b8 : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7]
theorem b9 : bernoulli' 9 = 0 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8]
theorem b10 : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
theorem b11 : bernoulli' 11 = 0 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
theorem b12 : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
theorem E₁₂_coeff (n : ℕ) : (qExpansion 1 E₁₂).coeff n = if n = 0 then 1 else (65520 / 691 : ℂ) * (σ 11 n : ℕ) := by
  have h : bernoulli 12 = -691 / 2730 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), b12]
  rw [E₁₂, E_qExpansion_coeff _ ⟨6, rfl⟩, h]; norm_num
theorem E₆_coeff (n : ℕ) : (qExpansion 1 E₆).coeff n = if n = 0 then 1 else (-504 : ℂ) * (σ 5 n : ℕ) := by
  have h : bernoulli 6 = 1 / 42 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), b6]
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩, h]; norm_num
theorem E₄_coeff (n : ℕ) : (qExpansion 1 E₄).coeff n = if n = 0 then 1 else (240 : ℂ) * (σ 3 n : ℕ) := by
  have h : bernoulli 4 = -1 / 30 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), b4]
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, h]; norm_num

@[irreducible] noncomputable def twelfth : ModularForm 𝒮ℒ 12 := E₁₂ - ModularForm.mcast (by decide) (E₆.pow 2)
theorem twelfth_series : qExpansion 1 twelfth = qExpansion 1 E₁₂ - qExpansion 1 E₆ * qExpansion 1 E₆ := by
  simp only [twelfth, FunLike.coe_sub, coe_mcast, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  ring
theorem twelfth_cusp : IsCuspForm twelfth := by
  rw [isCuspForm_iff_coeffZero_eq_zero, twelfth_series, map_sub, PowerSeries.coeff_mul]
  simp [-PowerSeries.coeff_zero_eq_constantCoeff, E₁₂_coeff, E₆_coeff]
/-- The product of the two series, with the terms of σ 5 0 = 0 added. -/
theorem square_coeff (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 E₆ * qExpansion 1 E₆).coeff n =
    -1008 * (σ 5 n : ℕ) + 254016 * ((∑ k ∈ Finset.range n, σ 5 k * σ 5 (n - k) : ℕ) : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [E₆_coeff, Nat.succ_eq_add_one, Nat.sub_self, Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_true, ite_false]
  have : ∀ k ∈ Finset.range m, ((if m + 1 - (k + 1) = 0 then (1 : ℂ) else -504 * (σ 5 (m + 1 - (k + 1)) : ℕ))) = -504 * (σ 5 (m + 1 - (k + 1)) : ℕ) := fun k hk =>
    ite_eq_right (by have := Finset.mem_range.mp hk; omega)
  rw [Finset.sum_congr rfl fun k hk => by rw [this k hk]]
  rw [show σ 5 0 = 0 from (σ 5).map_zero, zero_mul, add_zero]
  push_cast
  rw [Finset.mul_sum, show ∀ x y : ℂ, x + 1 * (-504 * y) + -504 * y * 1 = -1008 * y + x by intros; ring]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring
theorem twelfth_coeff (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 twelfth).coeff n =
    65520 / 691 * (σ 11 n : ℕ) + 1008 * (σ 5 n : ℕ) - 254016 * ((∑ k ∈ Finset.range n, σ 5 k * σ 5 (n - k) : ℕ) : ℂ) := by
  rw [twelfth_series, map_sub, square_coeff n hn, E₁₂_coeff, ite_eq_right hn]; ring
theorem tau_formula (n : ℕ) (hn : n ≠ 0) : 756 * (qExpansion 1 ModularForm.discriminant).coeff n =
    65 * (σ 11 n : ℕ) + 691 * (σ 5 n : ℕ) - 174132 * ((∑ k ∈ Finset.range n, σ 5 k * σ 5 (n - k) : ℕ) : ℂ) := by
  obtain ⟨g, hg⟩ := twelfth_cusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgE : (g : ℍ → ℂ) = twelfth := congrArg DFunLike.coe hg
  have e : qExpansion 1 twelfth = c • qExpansion 1 ModularForm.discriminant := by
    have hcΔ : (c • (CuspForm.discriminant : ℍ → ℂ)) = g := by rw [← hc]; rfl
    have hgΔ := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
    rw [hcΔ, hgE] at hgΔ; exact hgΔ
  have e1 := congrArg (PowerSeries.coeff 1) e
  have en := congrArg (PowerSeries.coeff n) e
  rw [PowerSeries.coeff_smul, twelfth_coeff _ (by norm_num), discriminant_qExpansion_coeff_one] at e1
  rw [PowerSeries.coeff_smul, twelfth_coeff _ hn, smul_eq_mul] at en
  have hc' : c = 762048 / 691 := by
    rw [smul_eq_mul, mul_one] at e1; rw [← e1]; simp; norm_num
  rw [hc'] at en
  linear_combination -(691 / 1008 : ℂ) * en

/- === the coefficients are integers === -/
theorem divides_twelve (n : ℕ) : 12 ∣ 5 * σ 3 n + 7 * σ 5 n := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have h : ∀ r : ZMod 12, 5 * r ^ 3 + 7 * r ^ 5 = 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h d
noncomputable def cubes : PowerSeries ℤ := .mk fun n => (σ 3 n : ℕ)
noncomputable def fifths : PowerSeries ℤ := .mk fun n => (σ 5 n : ℕ)
noncomputable def twelfths : PowerSeries ℤ := .mk fun n => ((5 * σ 3 n + 7 * σ 5 n) / 12 : ℕ)
theorem twelfths_eq : 12 * twelfths = 5 * cubes + 7 * fifths := by
  ext n
  have h := Nat.mul_div_cancel' (divides_twelve n)
  rw [show (12 : PowerSeries ℤ) = PowerSeries.C 12 from (map_ofNat _ 12).symm, show (5 : PowerSeries ℤ) = PowerSeries.C 5 from (map_ofNat _ 5).symm,
    show (7 : PowerSeries ℤ) = PowerSeries.C 7 from (map_ofNat _ 7).symm, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    twelfths, cubes, fifths, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact_mod_cast h
noncomputable def integralTau : PowerSeries ℤ := twelfths + 100 * cubes ^ 2 + 8000 * cubes ^ 3 - 147 * fifths ^ 2
theorem E₄_series : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * cubes) := by
  ext n
  rw [E₄_coeff, PowerSeries.coeff_map, show (240 : PowerSeries ℤ) = PowerSeries.C 240 from (map_ofNat _ 240).symm, map_add, PowerSeries.coeff_C_mul, cubes, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp
theorem E₆_series : qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * fifths) := by
  ext n
  rw [E₆_coeff, PowerSeries.coeff_map, show (504 : PowerSeries ℤ) = PowerSeries.C 504 from (map_ofNat _ 504).symm, map_sub, PowerSeries.coeff_C_mul, fifths, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp
noncomputable def difference : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
theorem difference_series : qExpansion 1 difference = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
  simp only [difference, FunLike.coe_sub, coe_mcast, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
theorem difference_eq : (difference : ℍ → ℂ) = (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) := by
  ext z
  have := discriminant_eq_E₄_cube_sub_E₆_sq z
  simp only [difference, FunLike.coe_sub, coe_mcast, coe_pow, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant]
  rw [this]; ring
theorem tau_integral : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) integralTau := by
  have h := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) CuspForm.discriminant
  rw [← difference_eq, difference_series, E₄_series, E₆_series, ← map_pow, ← map_pow, ← map_sub] at h
  have e : (1 + 240 * cubes) ^ 3 - (1 - 504 * fifths) ^ 2 = PowerSeries.C (1728 : ℤ) * integralTau := by
    rw [show PowerSeries.C (1728 : ℤ) = (1728 : PowerSeries ℤ) from map_ofNat _ 1728, integralTau]
    linear_combination -(144 : PowerSeries ℤ) * twelfths_eq
  rw [e, map_mul, PowerSeries.map_C] at h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul] at hn
  have : (Int.castRingHom ℂ) 1728 = 1728 := by norm_num
  rw [this] at hn
  exact (mul_left_cancel₀ (by norm_num) hn).symm
theorem discriminantCoefficient_spec (n : ℕ) : ((discriminantCoefficient n : ℤ) : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff n := by
  rw [discriminantCoefficient, tau_integral, PowerSeries.coeff_map]; simp
theorem discriminantCoefficient_formula (n : ℕ) : 756 * discriminantCoefficient n =
    (65 * σ 11 n + 691 * σ 5 n : ℕ) - (174132 * ∑ k ∈ Finset.range n, σ 5 k * σ 5 (n - k) : ℕ) := by
  have h : (756 : ℂ) * discriminantCoefficient n = 65 * (σ 11 n : ℕ) + 691 * (σ 5 n : ℕ) - 174132 * ((∑ k ∈ Finset.range n, σ 5 k * σ 5 (n - k) : ℕ) : ℂ) := by
    rw [discriminantCoefficient_spec]
    by_cases hn : n = 0
    · subst hn
      have : PowerSeries.constantCoeff integralTau = 0 := by simp [integralTau, cubes, fifths, twelfths, PowerSeries.constantCoeff_mk]
      rw [tau_integral, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, this]; simp
    · exact tau_formula n hn
  exact_mod_cast h

/- === TypeTheory's steps === -/
def tauSum (n m : ℕ) : ℕ := ∑ k ∈ Finset.range m, sigma 5 k * sigma 5 (n - k)
theorem tauSum_zero (n : ℕ) : 0 = tauSum n 0 := rfl
theorem tauSum_succ (n k : ℕ) : tauSum n k + sigma 5 k * sigma 5 (Nat.sub n k) = tauSum n (k + 1) := (Finset.sum_range_succ _ _).symm
theorem discriminantCoefficient_eq (n : ℕ) :
    Int.fdiv (Int.sub (Int.ofNat (65 * sigma 11 n + 691 * sigma 5 n)) (Int.ofNat (174132 * tauSum n n))) (Int.ofNat 756) = discriminantCoefficient n := by
  have h : Int.sub (Int.ofNat (65 * sigma 11 n + 691 * sigma 5 n)) (Int.ofNat (174132 * tauSum n n)) = Int.ofNat 756 * discriminantCoefficient n :=
    (discriminantCoefficient_formula n).symm
  rw [h]; exact Int.mul_fdiv_cancel_left _ (by decide)
/-- 0 for negative numbers. -/
noncomputable def integerDiscriminantCoefficient (x : ℤ) : ℤ := if x < 0 then 0 else discriminantCoefficient x.natAbs
theorem integerDiscriminantCoefficient_negative (x : ℤ) (h : less x (Int.ofNat 0)) : Int.ofNat 0 = integerDiscriminantCoefficient x := (ite_eq_left (show x < 0 from h)).symm
theorem integerDiscriminantCoefficient_nonnegative (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : discriminantCoefficient x.natAbs = integerDiscriminantCoefficient x :=
  (ite_eq_right (show ¬ x < 0 from h)).symm

end TypeTheory
