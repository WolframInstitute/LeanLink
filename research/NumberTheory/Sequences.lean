/- FareySequence, PrimitiveRoot from a bound, and ChineseRemainder. -/
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.GCD
import Decompositions
import Searches

namespace TypeTheory

/- === FareySequence === -/
/-- The fractions from 0 to 1 whose denominators in lowest terms are at most n. -/
def fareys (n : ℕ) : Finset ℚ := (((Finset.range (n + 1)) ×ˢ (Finset.Icc 1 n)).filter fun p => p.1 ≤ p.2).image fun p => (p.1 : ℚ) / p.2
theorem den_quotient (a b : ℕ) : ((a : ℚ) / b).den ∣ b := by
  have := Rat.den_dvd a b
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at this
  exact Int.natCast_dvd_natCast.mp this
theorem mem_fareys (n : ℕ) (q : ℚ) : q ∈ fareys n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  simp only [fareys, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨_, hb, hn⟩, hab⟩, rfl⟩
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    refine ⟨by positivity, (div_le_one hb').mpr (by exact_mod_cast hab), le_trans (Nat.le_of_dvd hb ?_) hn⟩
    exact den_quotient a b
  · rintro ⟨h0, h1, hn⟩
    have hnum : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
    have hle : q.num ≤ q.den := by
      have := Rat.num_div_den q
      have hd : (0 : ℚ) < q.den := by exact_mod_cast q.pos
      rw [← this, div_le_one hd] at h1; exact_mod_cast h1
    refine ⟨q.num.toNat, q.den, ⟨⟨by omega, q.pos, hn⟩, by omega⟩, ?_⟩
    have : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast congrArg (Int.cast (R := ℚ)) hnum
    rw [this]; exact Rat.num_div_den q
/-- All of them in increasing order. -/
def fareySequence (n : ℕ) : List ℚ := (fareys n).sort (· ≤ ·)
/-- TypeTheory's steps from the neighbors a / b and c / d to the next one. -/
def fareyFrom (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℚ
  | 0, _, _, _, _ => []
  | t + 1, a, b, c, d => ((a : ℕ) : ℚ) / ((b : ℕ) : ℚ) :: if a = b then [] else fareyFrom n t c d ((n + b) / d * c - a) ((n + b) / d * d - b)
theorem fareyFrom_zero (n a b c d : ℕ) : [] = fareyFrom n 0 a b c d := rfl
theorem fareyFrom_last (n t a b c d : ℕ) (h : a = b) : [Rat.mul (Rat.ofInt (Int.ofNat a)) (Rat.inv (Rat.ofInt (Int.ofNat b)))] = fareyFrom n (t + 1) a b c d := by
  rw [fareyFrom, ite_eq_left h, div_eq_mul_inv]; rfl
theorem fareyFrom_step (n t a b c d : ℕ) (h : ¬ a = b) :
    Rat.mul (Rat.ofInt (Int.ofNat a)) (Rat.inv (Rat.ofInt (Int.ofNat b))) :: fareyFrom n t c d (Nat.sub (quotient (n + b) d * c) a) (Nat.sub (quotient (n + b) d * d) b) =
      fareyFrom n (t + 1) a b c d := by
  rw [fareyFrom, ite_eq_right h, div_eq_mul_inv, quotient_eq]; rfl
theorem fareyFrom_spec (n t : ℕ) : ∀ a b c d : ℕ, 1 ≤ b → b ≤ n → 1 ≤ d → d ≤ n → n < b + d → a ≤ b → b * c = a * d + 1 → (n : ℚ) ^ 2 * (1 - a / b) + 1 ≤ t →
    (fareyFrom n t a b c d).Pairwise (· < ·) ∧ ∀ q : ℚ, q ∈ fareyFrom n t a b c d ↔ (a : ℚ) / b ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  induction t with
  | zero =>
    intro a b c d hb _ _ _ _ hab _ ht
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have : (a : ℚ) / b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
    have : 0 ≤ (n : ℚ) ^ 2 * (1 - a / b) := mul_nonneg (by positivity) (by linarith)
    push_cast at ht; linarith
  | succ t ih =>
    intro a b c d hb hbn hd hdn hn hab hc ht
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have hcq : (b : ℚ) * c = a * d + 1 := by exact_mod_cast hc
    have hden : ((a : ℚ) / b).den ≤ n := by
      refine le_trans (Nat.le_of_dvd hb ?_) hbn
      exact den_quotient a b
    have hle : (a : ℚ) / b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
    rw [fareyFrom]
    by_cases h : a = b
    · subst h
      rw [ite_eq_left rfl, div_self hb'.ne']
      refine ⟨List.pairwise_singleton _ _, fun q => ?_⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨le_rfl, le_rfl, by simpa using hb.trans hbn⟩
      · rintro ⟨h1, h2, _⟩; exact le_antisymm h2 h1
    · rw [ite_eq_right h]
      have hlt : a < b := lt_of_le_of_ne hab h
      have hcd : c ≤ d := by
        by_contra g
        have g : d + 1 ≤ c := by omega
        nlinarith [Nat.mul_le_mul_left b g, Nat.mul_le_mul_right d (show a + 1 ≤ b from hlt)]
      set k := (n + b) / d with hk
      have k1 : k * d ≤ n + b := Nat.div_mul_le_self _ _
      have k2 : n + b < k * d + d := by have := Nat.lt_div_mul_add (a := n + b) hd; exact this
      have hbk : b < k * d := by omega
      have hak : a ≤ k * c := by
        by_contra g
        have g : k * c + 1 ≤ a := by omega
        have : b * (k * c) = k * (a * d) + k := by rw [show b * (k * c) = k * (b * c) by ring, hc]; ring
        nlinarith [Nat.mul_le_mul_left b g, Nat.mul_le_mul_left a hbk.le]
      have hstep : d * (k * c - a) = c * (k * d - b) + 1 := by
        zify [hak, hbk.le]; have : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hc
        linear_combination this
      have hfrac : (c : ℚ) / d = a / b + 1 / (b * d) := by field_simp; linear_combination hcq
      have hbd : 1 ≤ (n : ℚ) ^ 2 * (1 / (b * d)) := by
        rw [mul_one_div, one_le_div (by positivity)]
        have := Nat.mul_le_mul hbn hdn
        have h2 : ((b * d : ℕ) : ℚ) ≤ ((n * n : ℕ) : ℚ) := by exact_mod_cast this
        push_cast at h2; nlinarith
      obtain ⟨s, m⟩ := ih c d (k * c - a) (k * d - b) hd hdn (by omega) (by omega) (by omega) hcd hstep (by
        rw [hfrac]; push_cast at ht; nlinarith)
      have hac : (a : ℚ) / b < c / d := by rw [hfrac]; have : (0 : ℚ) < 1 / (b * d) := by positivity
                                           linarith
      refine ⟨List.pairwise_cons.mpr ⟨fun q hq => lt_of_lt_of_le hac ((m q).mp hq).1, s⟩, fun q => ?_⟩
      rw [List.mem_cons, m]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨le_rfl, hle, hden⟩
        · exact ⟨hac.le.trans h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases h1.eq_or_lt with e | e
        · exact Or.inl e.symm
        refine Or.inr ⟨?_, h2, h3⟩
        by_contra g
        rw [not_le] at g
        have hq := Rat.num_div_den q
        have hy : (0 : ℚ) < q.den := by exact_mod_cast q.pos
        rw [← hq] at e g
        rw [div_lt_div_iff₀ hb' hy] at e
        rw [div_lt_div_iff₀ hy hd'] at g
        have e' : (a : ℤ) * q.den + 1 ≤ q.num * b := by exact_mod_cast e
        have g' : q.num * (d : ℤ) + 1 ≤ c * q.den := by exact_mod_cast g
        have hz : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hc
        have key : (q.den : ℤ) = b * (c * q.den - q.num * d) + d * (q.num * b - a * q.den) := by linear_combination -(q.den : ℤ) * hz
        have : (b : ℤ) + d ≤ q.den := by
          rw [key]; nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c * q.den - q.num * d by linarith) (show (0 : ℤ) ≤ b by omega),
            mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q.num * b - a * q.den by linarith) (show (0 : ℤ) ≤ d by omega)]
        omega
theorem fareySequence_eq (n : ℕ) (h : Nat.le 1 n) : fareyFrom n (n ^ 2 + 1) 0 1 1 n = fareySequence n := by
  have h' : 1 ≤ n := h
  obtain ⟨s, m⟩ := fareyFrom_spec n (n ^ 2 + 1) 0 1 1 n le_rfl h' h' le_rfl (by omega) (by omega) (by omega) (by push_cast; simp)
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) s (Finset.sortedLT_sort _).pairwise fun q => ?_
  rw [m, fareySequence, Finset.mem_sort, mem_fareys]; simp
/-- The k-th member, counted from 1, and 0 if there is none. -/
def elementAt : List ℚ → ℕ → ℕ → ℚ
  | [], _, _ => 0
  | x :: l, k, p => if p = k then x else elementAt l k (p + 1)
theorem elementAt_nil (k p : ℕ) : Rat.ofInt (Int.ofNat 0) = elementAt [] k p := rfl
theorem elementAt_here (x : ℚ) (l : List ℚ) (k p : ℕ) (h : p = k) : x = elementAt (x :: l) k p := (ite_eq_left h).symm
theorem elementAt_there (x : ℚ) (l : List ℚ) (k p : ℕ) (h : ¬ p = k) : elementAt l k (p + 1) = elementAt (x :: l) k p := (ite_eq_right h).symm
theorem elementAt_eq (l : List ℚ) (k : ℕ) : ∀ p, elementAt l k p = if p ≤ k then l.getD (k - p) 0 else 0 := by
  induction l with
  | nil => intro p; simp [elementAt]
  | cons x l ih =>
    intro p
    rw [elementAt, ih]
    rcases lt_trichotomy p k with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left (by omega), ite_eq_left h.le, show k - p = (k - (p + 1)) + 1 by omega, List.getD_cons_succ]
    · subst h; simp
    · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_right (by omega)]
def fareyNumber (n k : ℕ) : ℚ := if 1 ≤ k then (fareySequence n).getD (k - 1) 0 else 0
theorem fareyNumber_eq (n k : ℕ) : elementAt (fareySequence n) k 1 = fareyNumber n k := elementAt_eq _ _ _

/- === PrimitiveRoot from a bound === -/
/-- The least primitive root modulo n that is at least k and below n, and 0 if there is none: the infimum of no numbers is 0. -/
noncomputable def rootFrom (n k : ℕ) : ℕ := sInf {g | k ≤ g ∧ g < n ∧ order (Int.ofNat g) n = Nat.totient n}
theorem rootFrom_eq (n k : ℕ) (t : ℕ → Bool) (ht : ∀ g, t g = true ↔ order (Int.ofNat g) n = Nat.totient n) : firstFrom t (Nat.sub n k) k = rootFrom n k := by
  show firstFrom t (n - k) k = _
  by_cases h : ∃ g, k ≤ g ∧ g < n ∧ order (Int.ofNat g) n = Nat.totient n
  · obtain ⟨h1, h2, h3⟩ : rootFrom n k ∈ {g | k ≤ g ∧ g < n ∧ order (Int.ofNat g) n = Nat.totient n} := Nat.sInf_mem h
    exact firstFrom_found t _ ((ht _).mpr h3) (n - k) k h1 (by omega) fun r a b c => Nat.notMem_of_lt_sInf b ⟨a, by omega, (ht r).mp c⟩
  · have e : {g | k ≤ g ∧ g < n ∧ order (Int.ofNat g) n = Nat.totient n} = ∅ := Set.eq_empty_of_forall_notMem fun g a => h ⟨g, a⟩
    rw [rootFrom, e, Nat.sInf_empty]
    exact firstFrom_none t (n - k) k fun r a b c => h ⟨r, a, by omega, (ht r).mp c⟩

/- === ChineseRemainder === -/
/-- x is congruent to each number of the first list modulo the number at the same place in the second, which is positive. -/
def Congruent : List ℤ → List ℕ → ℕ → Prop
  | [], [], _ => True
  | r :: rs, m :: ms, x => (0 < m ∧ (x : ℤ) ≡ r [ZMOD m]) ∧ Congruent rs ms x
  | _, _, _ => False
/-- The least such natural number, and 0 if there is none. -/
noncomputable def chineseRemainder (rs : List ℤ) (ms : List ℕ) : ℕ := sInf {x | Congruent rs ms x}
/-- One more congruence x = b modulo n on top of x = a modulo m, as the new residue and modulus; empty if they contradict. -/
def merged (a m : ℕ) (b : ℤ) (n : ℕ) : List ℕ :=
  if 0 < m ∧ 0 < n ∧ ((Nat.gcd m n : ℕ) : ℤ) ∣ b - a then
    [a + m * Int.toNat (Int.fmod (Int.fdiv (b - a) (Nat.gcd m n : ℕ) * (inverse (Int.ofNat (m / Nat.gcd m n)) (n / Nat.gcd m n) : ℕ)) (n / Nat.gcd m n : ℕ)), m * (n / Nat.gcd m n)]
  else []
theorem merged_yes (a m : ℕ) (b : ℤ) (n : ℕ) (h1 : Nat.le 1 m) (h2 : Nat.le 1 n) (h3 : Int.ofNat (Nat.gcd m n) ∣ Int.sub b (Int.ofNat a)) :
    [a + m * Int.toNat (Int.fmod (Int.mul (Int.fdiv (Int.sub b (Int.ofNat a)) (Int.ofNat (Nat.gcd m n))) (Int.ofNat (inverse (Int.ofNat (Nat.div m (Nat.gcd m n))) (Nat.div n (Nat.gcd m n))))) (Int.ofNat (Nat.div n (Nat.gcd m n)))), m * Nat.div n (Nat.gcd m n)]
      = merged a m b n := (ite_eq_left ⟨h1, h2, h3⟩).symm
theorem merged_no (a m : ℕ) (b : ℤ) (n : ℕ) (h : Nat.le 1 m → Nat.le 1 n → Int.ofNat (Nat.gcd m n) ∣ Int.sub b (Int.ofNat a) → False) : [] = merged a m b n :=
  (ite_eq_right fun g => h g.1 g.2.1 g.2.2).symm
theorem merged_coprime (m n : ℕ) (h1 : Nat.le 1 m) : Int.gcd (Int.ofNat (Nat.div m (Nat.gcd m n))) (Int.ofNat (Nat.div n (Nat.gcd m n))) = 1 :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n h1)
theorem merged_positive (m n : ℕ) (h2 : Nat.le 1 n) : Nat.le 1 (Nat.div n (Nat.gcd m n)) :=
  Nat.div_pos (Nat.le_of_dvd h2 (Nat.gcd_dvd_right m n)) (Nat.gcd_pos_of_pos_right m h2)
/-- A residue and a modulus that stand for exactly the numbers with a property, or nothing if no number has it. -/
def Solves (l : List ℕ) (P : ℕ → Prop) : Prop := (l = [] ∧ ∀ x, ¬ P x) ∨ ∃ a m, l = [a, m] ∧ a < m ∧ ∀ x, P x ↔ (x : ℤ) ≡ a [ZMOD m]
theorem merged_solves (a m : ℕ) (b : ℤ) (n : ℕ) (ha : a < m) : Solves (merged a m b n) fun x => (0 < n ∧ (x : ℤ) ≡ b [ZMOD n]) ∧ (x : ℤ) ≡ a [ZMOD m] := by
  have hm : 0 < m := by omega
  by_cases h : 0 < m ∧ 0 < n ∧ ((Nat.gcd m n : ℕ) : ℤ) ∣ b - a
  · obtain ⟨_, hn, hd⟩ := h
    right
    have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    set g := Nat.gcd m n with eg
    have hn' : 0 < n / g := merged_positive m n hn
    have : NeZero (n / g) := ⟨hn'.ne'⟩
    obtain ⟨c, hc⟩ := hd
    have ec : Int.fdiv (b - a) (g : ℕ) = c := by rw [hc]; exact Int.mul_fdiv_cancel_left _ (by omega)
    set t := Int.toNat (Int.fmod (Int.fdiv (b - a) (g : ℕ) * (inverse (Int.ofNat (m / g)) (n / g) : ℕ)) (n / g : ℕ)) with et
    have hnz : ((n / g : ℕ) : ℤ) ≠ 0 := by omega
    have e0 : (t : ℤ) = c * (inverse (Int.ofNat (m / g)) (n / g) : ℕ) % ((n / g : ℕ) : ℤ) := by
      rw [et, ec, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hnz)
    have ht : t < n / g := by have := Int.emod_lt_of_pos (c * (inverse (Int.ofNat (m / g)) (n / g) : ℕ)) (show (0 : ℤ) < (n / g : ℕ) by omega); omega
    have hmg : (m : ℤ) = g * (m / g : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
    have hng : (n : ℤ) = g * (n / g : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
    have key : ((n / g : ℕ) : ℤ) ∣ (m / g : ℕ) * t - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hu : IsUnit (((Int.ofNat (m / g) : ℤ)) : ZMod (n / g)) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact merged_coprime m n hm))
      have e1 : ((t : ℤ) : ZMod (n / g)) = c * (((Int.ofNat (m / g) : ℤ)) : ZMod (n / g))⁻¹ := by
        rw [e0, ZMod.intCast_mod, Int.cast_mul, Int.cast_natCast, inverse, ZMod.natCast_zmod_val]
      rw [Int.cast_sub, Int.cast_mul, e1, mul_left_comm]
      show (c : ZMod (n / g)) * ((((Int.ofNat (m / g) : ℤ)) : ZMod (n / g)) * _) - c = 0
      rw [ZMod.mul_inv_of_unit _ hu, mul_one, sub_self]
    have hx : (((a + m * t : ℕ)) : ℤ) ≡ b [ZMOD n] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      obtain ⟨u, hu⟩ := key
      exact ⟨u, by push_cast; rw [hng, mul_assoc, ← hu]; linear_combination t * hmg - hc⟩
    have hy : (((a + m * t : ℕ)) : ℤ) ≡ a [ZMOD m] := by push_cast; exact (Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩)
    refine ⟨a + m * t, m * (n / g), ite_eq_left ⟨hm, hn, ⟨c, hc⟩⟩, ?_, fun x => ?_⟩
    · have := Nat.mul_le_mul_left m (show t + 1 ≤ n / g from ht); rw [Nat.mul_add, Nat.mul_one] at this; omega
    · have hl : ((m * (n / g) : ℕ) : ℤ) = Int.lcm m n := by
        rw [Int.lcm_natCast_natCast, Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right m n)]
      rw [hl]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩
        exact (Int.modEq_iff_dvd.mpr (Int.coe_lcm_dvd (Int.modEq_iff_dvd.mp (h2.trans hy.symm).symm) (Int.modEq_iff_dvd.mp (h1.trans hx.symm).symm))).symm
      · intro h
        exact ⟨⟨hn, (h.of_dvd (Int.dvd_lcm_right _ _)).trans hx⟩, (h.of_dvd (Int.dvd_lcm_left _ _)).trans hy⟩
  · refine Or.inl ⟨ite_eq_right h, fun x g => h ⟨hm, g.1.1, ?_⟩⟩
    have h1 := Int.modEq_iff_dvd.mp g.1.2
    have h2 := Int.modEq_iff_dvd.mp g.2
    have h3 := dvd_sub ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)).trans h1) ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)).trans h2)
    rwa [show b - (x : ℤ) - (a - x) = b - a by ring] at h3
/-- TypeTheory's residue and modulus for all the congruences, from the last. -/
def solution : List ℤ → List ℕ → List ℕ
  | [], [] => [0, 1]
  | r :: rs, m :: ms => match solution rs ms with
    | [a, k] => merged a k r m
    | _ => []
  | _, _ => []
theorem solution_nil : [0, 1] = solution [] [] := rfl
theorem solution_left (m : ℕ) (ms : List ℕ) : [] = solution [] (m :: ms) := rfl
theorem solution_right (r : ℤ) (rs : List ℤ) : [] = solution (r :: rs) [] := rfl
theorem solution_none (r : ℤ) (rs : List ℤ) (m : ℕ) (ms : List ℕ) (h : [] = solution rs ms) : [] = solution (r :: rs) (m :: ms) := by rw [solution, ← h]
theorem solution_some (a k : ℕ) (r : ℤ) (rs : List ℤ) (m : ℕ) (ms : List ℕ) (h : [a, k] = solution rs ms) : merged a k r m = solution (r :: rs) (m :: ms) := by rw [solution, ← h]
theorem solution_solves (rs : List ℤ) : ∀ ms, Solves (solution rs ms) (Congruent rs ms) := by
  induction rs with
  | nil =>
    intro ms
    rcases ms with _ | ⟨m, ms⟩
    · exact Or.inr ⟨0, 1, rfl, one_pos, fun x => ⟨fun _ => by simpa using Int.modEq_one, fun _ => trivial⟩⟩
    · exact Or.inl ⟨rfl, fun x h => h⟩
  | cons r rs ih =>
    intro ms
    rcases ms with _ | ⟨m, ms⟩
    · exact Or.inl ⟨rfl, fun x h => h⟩
    · rcases ih ms with ⟨e, h⟩ | ⟨a, k, e, ha, h⟩
      · rw [← solution_none r rs m ms e.symm]; exact Or.inl ⟨rfl, fun x g => h x g.2⟩
      · rw [← solution_some a k r rs m ms e.symm]
        have := merged_solves a k r m ha
        simp only [← h] at this; exact this
def firstOf (l : List ℕ) : ℕ := l.headD 0
theorem chineseRemainder_eq (rs : List ℤ) (ms : List ℕ) : firstOf (solution rs ms) = chineseRemainder rs ms := by
  rcases solution_solves rs ms with ⟨e, h⟩ | ⟨a, m, e, ha, h⟩
  · rw [e, chineseRemainder, Set.eq_empty_of_forall_notMem (s := {x | Congruent rs ms x}) h, Nat.sInf_empty]; rfl
  · rw [e, chineseRemainder]
    have h1 : Congruent rs ms a := (h a).mpr (Int.ModEq.refl _)
    refine le_antisymm (le_csInf ⟨a, h1⟩ fun x hx => ?_) (Nat.sInf_le h1)
    have h2 := Int.natCast_modEq_iff.mp ((h x).mp hx)
    have h3 : x % m = a := by rw [h2]; exact Nat.mod_eq_of_lt ha
    show a ≤ x
    rw [← h3]; exact Nat.mod_le _ _
theorem chineseRemainder_nil (ms : List ℕ) : 0 = chineseRemainder [] ms := by
  rw [← chineseRemainder_eq]; rcases ms with _ | ⟨m, ms⟩ <;> rfl
theorem firstOf_nil : 0 = firstOf [] := rfl
theorem firstOf_cons (a : ℕ) (l : List ℕ) : a = firstOf (a :: l) := rfl
theorem succ_zero (n : ℕ) (h : n + 1 = 0) : False := absurd h (Nat.succ_ne_zero n)

end TypeTheory
