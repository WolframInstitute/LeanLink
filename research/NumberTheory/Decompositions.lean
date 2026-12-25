/- NumberDecompose, NumberExpand of a rational, and FactorInteger of an integer. -/
import Mathlib.Data.Rat.Floor
import ContinuedFractions
import Factorizations
import ListProducts

namespace TypeTheory

/- === NumberDecompose === -/
/-- How often each unit goes into what the units before it leave; the last number is a quotient. -/
def decomposed : ℚ → List ℚ → List ℚ
  | _, [] => []
  | x, [u] => [x / u]
  | x, u :: v :: l => (⌊x / u⌋ : ℚ) :: decomposed (x - ⌊x / u⌋ * u) (v :: l)
theorem decomposed_nil (x : ℚ) : [] = decomposed x [] := rfl
theorem decomposed_last (x u : ℚ) : [Rat.mul x (Rat.inv u)] = decomposed x [u] := by
  rw [decomposed, div_eq_mul_inv]; rfl
theorem decomposed_cons (x u v : ℚ) (l : List ℚ) :
    Rat.ofInt (floor (Rat.mul x (Rat.inv u))) :: decomposed (Rat.add x (Rat.mul (Rat.neg (Rat.ofInt (floor (Rat.mul x (Rat.inv u))))) u)) (v :: l)
      = decomposed x (u :: v :: l) := by
  have e : Rat.mul x (Rat.inv u) = x / u := (div_eq_mul_inv x u).symm
  rw [e, decomposed]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
  show x + -((⌊x / u⌋ : ℤ) : ℚ) * u = _; ring
/-- The numbers times the units add up to x, unless a unit is 0. -/
def Decomposes (x : ℚ) (units l : List ℚ) : Prop := l.length = units.length ∧ (List.zipWith (· * ·) l units).sum = x
theorem decomposed_sum (units : List ℚ) (hu : ∀ u ∈ units, u ≠ 0) : ∀ x, units ≠ [] → Decomposes x units (decomposed x units) := by
  induction units with
  | nil => intro x h; exact absurd rfl h
  | cons u l ih =>
    intro x _
    have h0 : u ≠ 0 := hu u (by simp)
    rcases l with _ | ⟨v, l⟩
    · refine ⟨rfl, ?_⟩
      rw [decomposed]; simp [div_mul_cancel₀ x h0]
    · obtain ⟨h1, h2⟩ := ih (fun w hw => hu w (by simp [hw])) (x - ⌊x / u⌋ * u) (by simp)
      refine ⟨by rw [decomposed, List.length_cons, h1]; rfl, ?_⟩
      rw [decomposed, List.zipWith_cons_cons, List.sum_cons, h2]; ring
def naturals (l : List ℕ) : List ℚ := l.map fun n : ℕ => (n : ℚ)
theorem naturals_nil (n : ℕ) : [] = decomposed (Rat.ofInt (Int.ofNat n)) (naturals []) := rfl
theorem naturals_last (n u : ℕ) : [Rat.mul (Rat.ofInt (Int.ofNat n)) (Rat.inv (Rat.ofInt (Int.ofNat u)))] = decomposed (Rat.ofInt (Int.ofNat n)) (naturals [u]) :=
  decomposed_last _ _
theorem naturals_cons (n u v : ℕ) (l : List ℕ) :
    Rat.ofInt (Int.ofNat (quotient n u)) :: decomposed (Rat.ofInt (Int.ofNat (mod n u))) (naturals (v :: l)) = decomposed (Rat.ofInt (Int.ofNat n)) (naturals (u :: v :: l)) := by
  have h : ⌊((n : ℕ) : ℚ) / ((u : ℕ) : ℚ)⌋ = ((n / u : ℕ) : ℤ) := by
    have := Rat.floor_intCast_div_natCast (n : ℤ) u
    push_cast at this ⊢; exact this
  show _ = decomposed ((n : ℕ) : ℚ) (((u : ℕ) : ℚ) :: ((v : ℕ) : ℚ) :: l.map fun n : ℕ => (n : ℚ))
  rw [decomposed, h, quotient_eq, mod_eq]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
  show ((n % u : ℕ) : ℚ) = (n : ℚ) - (((n / u : ℕ) : ℤ) : ℚ) * (u : ℚ)
  have := congrArg (Nat.cast (R := ℚ)) (Nat.div_add_mod n u)
  rw [Nat.cast_add, Nat.cast_mul] at this
  rw [Int.cast_natCast]; linarith
def negatedRationals (l : List ℚ) : List ℚ := l.map fun a => -a
theorem negatedRationals_nil : [] = negatedRationals [] := rfl
theorem negatedRationals_cons (a : ℚ) (l : List ℚ) : Rat.neg a :: negatedRationals l = negatedRationals (a :: l) := rfl
/-- For a negative x the numbers of -x negated. -/
def decomposition (x : ℚ) (units : List ℚ) : List ℚ := if x < 0 then negatedRationals (decomposed (-x) units) else decomposed x units
theorem decomposition_negative (x : ℚ) (u : List ℚ) (h : rationalLess x (Rat.ofInt (Int.ofNat 0))) : negatedRationals (decomposed (Rat.neg x) u) = decomposition x u :=
  (ite_eq_left (show x < 0 from h)).symm
theorem decomposition_nonnegative (x : ℚ) (u : List ℚ) (h : ¬ rationalLess x (Rat.ofInt (Int.ofNat 0))) : decomposed x u = decomposition x u :=
  (ite_eq_right (show ¬ x < 0 from h)).symm
theorem integerDecomposition_nonnegative (x : ℤ) (u : List ℚ) (h : Int.le (Int.ofNat 0) x) : decomposed (Rat.ofInt (Int.ofNat x.natAbs)) u = decomposition (Rat.ofInt x) u := by
  have h' : 0 ≤ x := h
  have e : Rat.ofInt (Int.ofNat x.natAbs) = Rat.ofInt x := congrArg Rat.ofInt (Int.natAbs_of_nonneg h')
  rw [e]
  exact (ite_eq_right (show ¬ ((x : ℤ) : ℚ) < 0 from not_lt.mpr (by exact_mod_cast h'))).symm
theorem integerDecomposition_negative (x : ℤ) (u : List ℚ) (h : ¬ Int.le (Int.ofNat 0) x) :
    negatedRationals (decomposed (Rat.ofInt (Int.ofNat x.natAbs)) u) = decomposition (Rat.ofInt x) u := by
  have h' : x < 0 := not_le.mp h
  have e : Rat.ofInt (Int.ofNat x.natAbs) = -((x : ℤ) : ℚ) := by
    show (((x.natAbs : ℕ) : ℤ) : ℚ) = _
    rw [Int.ofNat_natAbs_of_nonpos h'.le]; push_cast; rfl
  rw [e]
  exact (ite_eq_left (show ((x : ℤ) : ℚ) < 0 by exact_mod_cast h')).symm

/- === NumberExpand of a rational === -/
/-- The greatest multiple of w that is at most x. -/
def multipleBelow (w x : ℚ) : ℚ := ⌊x / w⌋ * w
def rationalExpandFrom : ℕ → ℕ → ℚ → ℚ → List ℚ
  | 0, _, r, _ => [r]
  | j + 1, b, r, w => multipleBelow w r :: rationalExpandFrom j b (r - multipleBelow w r) (w * (b : ℚ)⁻¹)
theorem rationalExpandFrom_zero (b : ℕ) (r w : ℚ) : [r] = rationalExpandFrom 0 b r w := rfl
theorem rationalExpandFrom_succ (j b : ℕ) (r w : ℚ) :
    Rat.mul (Rat.ofInt (floor (Rat.mul r (Rat.inv w)))) w :: rationalExpandFrom j b (Rat.add r (Rat.neg (Rat.mul (Rat.ofInt (floor (Rat.mul r (Rat.inv w)))) w))) (Rat.mul w (Rat.inv (Rat.ofInt (Int.ofNat b))))
      = rationalExpandFrom (j + 1) b r w := by
  have e : Rat.mul (Rat.ofInt (floor (Rat.mul r (Rat.inv w)))) w = multipleBelow w r := by
    rw [multipleBelow, div_eq_mul_inv]; rfl
  rw [e, rationalExpandFrom, sub_eq_add_neg]; rfl
/-- The digits of x in base b as numbers, from the first: the i-th is the multiple of b ^ (e - 1 - i) below x less that of
b ^ (e - i), where e is the number of digits of the integer part. The l-th and last number is all the rest. -/
def rationalExpandedTo (x : ℚ) (b l : ℕ) : List ℚ :=
  ((List.range (l - 1)).map fun i : ℕ => multipleBelow ((b : ℚ) ^ ((places ⌊x⌋.natAbs b : ℤ) - 1 - i)) x - multipleBelow ((b : ℚ) ^ ((places ⌊x⌋.natAbs b : ℤ) - i)) x)
    ++ [x - multipleBelow ((b : ℚ) ^ ((places ⌊x⌋.natAbs b : ℤ) - (l - 1 : ℕ))) x]
theorem multipleBelow_rest (x w : ℚ) (b : ℕ) (hw : w ≠ 0) :
    multipleBelow w (x - multipleBelow (w * b) x) = multipleBelow w x - multipleBelow (w * b) x := by
  have e : (x - multipleBelow (w * b) x) / w = x / w - ((⌊x / (w * b)⌋ * (b : ℤ) : ℤ) : ℚ) := by
    rw [multipleBelow]; push_cast; field_simp
  rw [multipleBelow, e, Int.floor_sub_intCast, multipleBelow, multipleBelow]; push_cast; ring
theorem rationalExpandFrom_eq (b : ℕ) (hb : (b : ℚ) ≠ 0) (x : ℚ) (t : ℕ) : ∀ e : ℤ, rationalExpandFrom t b (x - multipleBelow ((b : ℚ) ^ e) x) ((b : ℚ) ^ (e - 1)) =
    ((List.range t).map fun i : ℕ => multipleBelow ((b : ℚ) ^ (e - 1 - i)) x - multipleBelow ((b : ℚ) ^ (e - i)) x) ++ [x - multipleBelow ((b : ℚ) ^ (e - t)) x] := by
  induction t with
  | zero => intro e; simp [rationalExpandFrom]
  | succ t ih =>
    intro e
    have hw : (b : ℚ) ^ (e - 1) ≠ 0 := zpow_ne_zero _ hb
    have h1 : (b : ℚ) ^ e = (b : ℚ) ^ (e - 1) * b := by rw [← zpow_add_one₀ hb]; congr 1; ring
    have h2 : (b : ℚ) ^ (e - 1) * (b : ℚ)⁻¹ = (b : ℚ) ^ (e - 1 - 1) := (zpow_sub_one₀ hb (e - 1)).symm
    have h3 := multipleBelow_rest x ((b : ℚ) ^ (e - 1)) b hw
    rw [← h1] at h3
    rw [rationalExpandFrom, h3, h2, show x - multipleBelow ((b : ℚ) ^ e) x - (multipleBelow ((b : ℚ) ^ (e - 1)) x - multipleBelow ((b : ℚ) ^ e) x) = x - multipleBelow ((b : ℚ) ^ (e - 1)) x by ring,
      ih (e - 1), List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    refine congrArg₂ _ (by simp) (congrArg₂ _ (List.map_congr_left fun i _ => ?_) ?_)
    · show _ = multipleBelow ((b : ℚ) ^ (e - 1 - ((i + 1 : ℕ) : ℤ))) x - multipleBelow ((b : ℚ) ^ (e - ((i + 1 : ℕ) : ℤ))) x
      push_cast
      rw [show e - 1 - (i + 1 : ℤ) = e - 1 - 1 - i by ring, show e - (i + 1 : ℤ) = e - 1 - i by ring]
    · push_cast; rw [show e - (t + 1 : ℤ) = e - 1 - t by ring]
theorem below_places (n b : ℕ) (hb : 2 ≤ b) : n < b ^ places n b ∧ 1 ≤ places n b := by
  rw [places]
  split_ifs with h
  · subst h; exact ⟨by positivity, le_rfl⟩
  · refine ⟨Nat.lt_base_pow_length_digits (by omega), ?_⟩
    exact Nat.one_le_iff_ne_zero.mpr fun e => Nat.digits_ne_nil_iff_ne_zero.mpr h (List.length_eq_zero_iff.mp e)
theorem rationalExpandedTo_eq (x : ℚ) (b l : ℕ) (hx : ¬ rationalLess x (Rat.ofInt (Int.ofNat 0))) (hb : Nat.le 2 b) :
    rationalExpandFrom (Nat.sub l 1) b x (Rat.ofInt (Int.ofNat (b ^ Nat.sub (places (floor x).natAbs b) 1))) = rationalExpandedTo x b l := by
  have hb' : 2 ≤ b := hb
  have hx' : 0 ≤ x := not_lt.mp hx
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := below_places ⌊x⌋.natAbs b hb'
  have hf : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx'
  have hlt : x < (b : ℚ) ^ (places ⌊x⌋.natAbs b : ℤ) := by
    have : ⌊x⌋ + 1 ≤ ((b ^ places ⌊x⌋.natAbs b : ℕ) : ℤ) := by omega
    have h3 := Int.lt_floor_add_one x
    have h4 : ((⌊x⌋ + 1 : ℤ) : ℚ) ≤ (((b ^ places ⌊x⌋.natAbs b : ℕ) : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at h3 h4; rw [zpow_natCast]; linarith
  have h0 : multipleBelow ((b : ℚ) ^ (places ⌊x⌋.natAbs b : ℤ)) x = 0 := by
    have hp : (0 : ℚ) < (b : ℚ) ^ (places ⌊x⌋.natAbs b : ℤ) := by positivity
    have : ⌊x / (b : ℚ) ^ (places ⌊x⌋.natAbs b : ℤ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hp).mpr hlt⟩
    rw [multipleBelow, this]; simp
  have h := rationalExpandFrom_eq b hb0 x (l - 1) (places ⌊x⌋.natAbs b)
  rw [h0, sub_zero] at h
  have e : Rat.ofInt (Int.ofNat (b ^ Nat.sub (places (floor x).natAbs b) 1)) = (b : ℚ) ^ ((places ⌊x⌋.natAbs b : ℤ) - 1) := by
    show (((b ^ (places ⌊x⌋.natAbs b - 1) : ℕ) : ℤ) : ℚ) = _
    rw [show (places ⌊x⌋.natAbs b : ℤ) - 1 = ((places ⌊x⌋.natAbs b - 1 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
  rw [e]; exact h
/-- For a negative x the numbers of -x negated. -/
def rationalExpansion (x : ℚ) (b l : ℕ) : List ℚ := if x < 0 then negatedRationals (rationalExpandedTo (-x) b l) else rationalExpandedTo x b l
theorem rationalExpansion_negative (x : ℚ) (b l : ℕ) (h : rationalLess x (Rat.ofInt (Int.ofNat 0))) :
    negatedRationals (rationalExpandedTo (Rat.neg x) b l) = rationalExpansion x b l := (ite_eq_left (show x < 0 from h)).symm
theorem rationalExpansion_nonnegative (x : ℚ) (b l : ℕ) (h : ¬ rationalLess x (Rat.ofInt (Int.ofNat 0))) :
    rationalExpandedTo x b l = rationalExpansion x b l := (ite_eq_right (show ¬ x < 0 from h)).symm
/-- With as many numbers as the integer part has digits. -/
def wholeExpansion (x : ℚ) (b : ℕ) : List ℚ := rationalExpansion x b (places (floor (rationalAbs x)).natAbs b)
theorem wholeExpansion_eq (x : ℚ) (b : ℕ) : rationalExpansion x b (places (floor (rationalAbs x)).natAbs b) = wholeExpansion x b := rfl
theorem neg_not_negative (x : ℚ) (h : rationalLess x (Rat.ofInt (Int.ofNat 0))) : ¬ rationalLess (Rat.neg x) (Rat.ofInt (Int.ofNat 0)) :=
  not_lt.mpr (show 0 ≤ -x from neg_nonneg.mpr (show x < 0 from h).le)

/- === FactorInteger of an integer === -/
def integerPairs (l : List (List ℕ)) : List (List ℤ) := l.map fun p => p.map fun n : ℕ => (n : ℤ)
/-- The pairs of the absolute value, after [-1, 1] for a negative number; -1 has that pair alone. -/
def integerFactorPairs (x : ℤ) : List (List ℤ) :=
  if x < 0 then if x = -1 then [[-1, 1]] else [-1, 1] :: integerPairs (factorPairs x.natAbs) else integerPairs (factorPairs x.natAbs)
theorem factorPairs_unit (x : ℤ) (h : less x (Int.ofNat 0)) (g : x = Int.neg (Int.ofNat 1)) : [[Int.neg (Int.ofNat 1), Int.ofNat 1]] = integerFactorPairs x := by
  rw [integerFactorPairs, ite_eq_left (show x < 0 from h), ite_eq_left (show x = -1 from g)]; rfl
theorem factorPairs_negative (x : ℤ) (h : less x (Int.ofNat 0)) (g : ¬ x = Int.neg (Int.ofNat 1)) :
    [Int.neg (Int.ofNat 1), Int.ofNat 1] :: integerPairs (factorPairs x.natAbs) = integerFactorPairs x := by
  rw [integerFactorPairs, ite_eq_left (show x < 0 from h), ite_eq_right (show ¬ x = -1 from g)]; rfl
theorem factorPairs_nonnegative (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : integerPairs (factorPairs x.natAbs) = integerFactorPairs x := by
  rw [integerFactorPairs, ite_eq_right (show ¬ x < 0 from h)]
def integers (l : List ℕ) : List ℤ := l.map fun n : ℕ => (n : ℤ)
theorem integers_nil : [] = integers [] := rfl
theorem integers_cons (n : ℕ) (l : List ℕ) : Int.ofNat n :: integers l = integers (n :: l) := rfl
theorem integerPairs_nil : [] = integerPairs [] := rfl
theorem integerPairs_cons (p : List ℕ) (l : List (List ℕ)) : integers p :: integerPairs l = integerPairs (p :: l) := rfl

end TypeTheory
