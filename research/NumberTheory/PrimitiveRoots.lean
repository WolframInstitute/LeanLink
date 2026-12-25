/- PrimitiveRoot: for an odd prime power, the least primitive root of the prime, raised by the prime where it does not lift. -/
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Polynomial.Identities
import Sequences
import PrimeFactors
import CountingFunctions

namespace TypeTheory
open Classical in
noncomputable def lifted (g p e : ℕ) : ℕ := if Nat.le 2 e ∧ Nat.mod (g ^ Nat.sub p 1) (p ^ 2) = 1 then g + p else g
theorem lifted_yes (g p e : ℕ) (h : Nat.le 2 e) (k : Nat.mod (g ^ Nat.sub p 1) (p ^ 2) = 1) : g + p = lifted g p e := (ite_eq_left ⟨h, k⟩).symm
theorem lifted_no (g p e : ℕ) (h : Nat.le 2 e → Nat.mod (g ^ Nat.sub p 1) (p ^ 2) = 1 → False) : g = lifted g p e := (ite_eq_right fun a => h a.1 a.2).symm
/-- The primitive root for a power z of an odd prime. -/
noncomputable def powerRoot (z : ℕ) : ℕ := lifted (rootFrom (Nat.minFac z) 1) (Nat.minFac z) (exponent (Nat.minFac z) z)
theorem powerRoot_eq (z : ℕ) : lifted (rootFrom (Nat.minFac z) 1) (Nat.minFac z) (exponent (Nat.minFac z) z) = powerRoot z := rfl
/-- n without one factor 2. -/
noncomputable def halved (n : ℕ) : ℕ := if mod n 2 = 0 then quotient n 2 else n
theorem halved_even (n : ℕ) (h : mod n 2 = 0) : quotient n 2 = halved n := (ite_eq_left h).symm
theorem halved_odd (n : ℕ) (h : ¬ mod n 2 = 0) : n = halved n := (ite_eq_right h).symm
open Classical in
noncomputable def rootOf (n z : ℕ) : ℕ :=
  if n = 2 then 1 else if n = 4 then 3 else if mod n 4 = 0 then 0 else
    if Nat.le 3 z ∧ primePower z then if z = n then powerRoot z else if mod (powerRoot z) 2 = 1 then powerRoot z else powerRoot z + z else 0
section
variable (n z : ℕ)
theorem rootOf_two (h : n = 2) : 1 = rootOf n z := by rw [rootOf, ite_eq_left h]
theorem rootOf_four (h2 : ¬ n = 2) (h : n = 4) : 3 = rootOf n z := by rw [rootOf, ite_eq_right h2, ite_eq_left h]
theorem rootOf_fours (h2 : ¬ n = 2) (h4 : ¬ n = 4) (h : mod n 4 = 0) : 0 = rootOf n z := by rw [rootOf, ite_eq_right h2, ite_eq_right h4, ite_eq_left h]
theorem rootOf_none (h2 : ¬ n = 2) (h4 : ¬ n = 4) (h0 : ¬ mod n 4 = 0) (h : Nat.le 3 z → primePower z → False) : 0 = rootOf n z := by
  rw [rootOf, ite_eq_right h2, ite_eq_right h4, ite_eq_right h0, ite_eq_right fun a => h a.1 a.2]
theorem rootOf_same (h2 : ¬ n = 2) (h4 : ¬ n = 4) (h0 : ¬ mod n 4 = 0) (a : Nat.le 3 z) (b : primePower z) (e : z = n) : powerRoot z = rootOf n z := by
  rw [rootOf, ite_eq_right h2, ite_eq_right h4, ite_eq_right h0, ite_eq_left ⟨a, b⟩, ite_eq_left e]
theorem rootOf_odd (h2 : ¬ n = 2) (h4 : ¬ n = 4) (h0 : ¬ mod n 4 = 0) (a : Nat.le 3 z) (b : primePower z) (e : ¬ z = n) (o : mod (powerRoot z) 2 = 1) : powerRoot z = rootOf n z := by
  rw [rootOf, ite_eq_right h2, ite_eq_right h4, ite_eq_right h0, ite_eq_left ⟨a, b⟩, ite_eq_right e, ite_eq_left o]
theorem rootOf_even (h2 : ¬ n = 2) (h4 : ¬ n = 4) (h0 : ¬ mod n 4 = 0) (a : Nat.le 3 z) (b : primePower z) (e : ¬ z = n) (o : ¬ mod (powerRoot z) 2 = 1) : powerRoot z + z = rootOf n z := by
  rw [rootOf, ite_eq_right h2, ite_eq_right h4, ite_eq_right h0, ite_eq_left ⟨a, b⟩, ite_eq_right e, ite_eq_right o]
end
noncomputable def primitiveRoot (n : ℕ) : ℕ := rootOf n (halved n)
theorem primitiveRoot_eq (n : ℕ) : rootOf n (halved n) = primitiveRoot n := rfl
theorem firstDivisor_eq (z : ℕ) (hz : Nat.le 3 z) (t : ℕ → Bool) (ht : ∀ d, t d = true ↔ d ∣ z) : firstFrom t z 2 = Nat.minFac z := by
  have hz' : 3 ≤ z := hz
  have hp := Nat.minFac_prime (show z ≠ 1 by omega)
  refine firstFrom_found t _ ((ht _).mpr (Nat.minFac_dvd z)) z 2 hp.two_le (by have := Nat.minFac_le (show 0 < z by omega); omega) fun r a b c => ?_
  exact absurd (Nat.minFac_le_of_dvd a ((ht r).mp c)) (by omega)
theorem minFac_two (z : ℕ) (hz : Nat.le 3 z) : Nat.le 2 (Nat.minFac z) := by
  have hz' : 3 ≤ z := hz
  exact (Nat.minFac_prime (by omega)).two_le
theorem one_le_of_three (z : ℕ) (h : Nat.le 3 z) : Nat.le 1 z := (by decide : 1 ≤ 3).trans h
theorem one_le_of_two (z : ℕ) (h : Nat.le 2 z) : Nat.le 1 z := (by decide : 1 ≤ 2).trans h

/- === it is a primitive root === -/
/-- g is a primitive root modulo n: its order is the number of units. -/
def IsRoot (g n : ℕ) : Prop := orderOf (g : ZMod n) = Nat.totient n
theorem order_nat (g n : ℕ) : order (Int.ofNat g) n = orderOf (g : ZMod n) := by rw [order]; congr 1; exact Int.cast_natCast g
theorem order_eq_of_iff (a b : ℕ) (m n : ℕ) (h : ∀ k : ℕ, (a : ZMod m) ^ k = 1 ↔ (b : ZMod n) ^ k = 1) : orderOf (a : ZMod m) = orderOf (b : ZMod n) :=
  orderOf_eq_orderOf_iff.mpr h
theorem root_cyclic (n : ℕ) (hn : 0 < n) (g : ℕ) (h : IsRoot g n) : IsCyclic (ZMod n)ˣ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hf : IsOfFinOrder (g : ZMod n) := orderOf_pos_iff.mp (by rw [h]; exact Nat.totient_pos.mpr hn)
  obtain ⟨u, hu⟩ := hf.isUnit
  refine isCyclic_of_orderOf_eq_card u ?_
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ← h, ← hu, orderOf_units]
theorem cyclic_root (n : ℕ) (hn : 0 < n) (h : IsCyclic (ZMod n)ˣ) : ∃ g, g < n ∧ IsRoot g n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu⟩ := h.exists_generator
  refine ⟨(u : ZMod n).val, ZMod.val_lt _, ?_⟩
  rw [IsRoot, ZMod.natCast_zmod_val, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
theorem rootFrom_prime (p : ℕ) (hp : p.Prime) : 1 ≤ rootFrom p 1 ∧ rootFrom p 1 < p ∧ IsRoot (rootFrom p 1) p := by
  obtain ⟨g, h1, h2⟩ := cyclic_root p hp.pos (ZMod.isCyclic_units_prime hp)
  have hne : {g | 1 ≤ g ∧ g < p ∧ order (Int.ofNat g) p = Nat.totient p}.Nonempty := by
    refine ⟨g, ?_, h1, (order_nat g p).trans h2⟩
    by_contra h0
    obtain rfl : g = 0 := by omega
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [IsRoot, Nat.cast_zero, orderOf_zero] at h2
    exact (Nat.totient_pos.mpr hp.pos).ne h2
  obtain ⟨a, b, c⟩ := Nat.sInf_mem hne
  exact ⟨a, b, (order_nat _ p).symm.trans c⟩
/-- A primitive root of p that is not a (p-1)-th root of 1 modulo p ^ 2 is one of every power of p. -/
theorem root_lifts (p r m : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hr : IsRoot r p) (hn : ¬ r ^ (p - 1) % p ^ 2 = 1) : IsRoot r (p ^ (m + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [IsRoot, Nat.totient_prime hp] at hr
  have e1 : ((r ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; rw [← hr]; exact pow_orderOf_eq_one _
  have e2 : (p : ℤ) ∣ (r : ℤ) ^ (p - 1) - 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mp e1
    have := (Nat.modEq_iff_dvd.mp this.symm); push_cast at this; exact this
  obtain ⟨a, ha⟩ := e2
  have hpa : ¬ (p : ℤ) ∣ a := fun ⟨b, hb⟩ => hn <| by
    have : ((1 : ℕ) : ℤ) ≡ ((r ^ (p - 1) : ℕ) : ℤ) [ZMOD (p ^ 2 : ℕ)] := Int.modEq_iff_dvd.mpr ⟨b, by push_cast; rw [ha, hb]; ring⟩
    have := Int.natCast_modEq_iff.mp this
    rw [← this]; exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by norm_num) hp.one_lt)
  have e3 : (r : ZMod (p ^ (m + 1))) ^ (p - 1) = 1 + (p : ZMod (p ^ (m + 1))) * a := by
    have h := congrArg (Int.cast (R := ZMod (p ^ (m + 1)))) ha
    push_cast at h; linear_combination h
  have e4 : orderOf ((r : ZMod (p ^ (m + 1))) ^ (p - 1)) = p ^ m := by rw [e3]; exact ZMod.orderOf_one_add_mul_prime hp h2 a hpa m
  have d : p - 1 ∣ orderOf (r : ZMod (p ^ (m + 1))) := by
    rw [← hr]
    refine orderOf_dvd_of_pow_eq_one ?_
    have h := congrArg (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)) (pow_orderOf_eq_one (r : ZMod (p ^ (m + 1))))
    rwa [map_pow, map_natCast, map_one] at h
  rw [orderOf_pow_of_dvd hp1.ne' d] at e4
  rw [IsRoot, Nat.totient_prime_pow_succ hp, ← e4, Nat.div_mul_cancel d]
theorem root_shift (p g : ℕ) (hp : p.Prime) (hg : ¬ p ∣ g) (h : g ^ (p - 1) % p ^ 2 = 1) : ¬ (g + p) ^ (p - 1) % p ^ 2 = 1 := by
  intro k
  have hp2 := hp.two_le
  have e := (Nat.ModEq.trans (show (g + p) ^ (p - 1) ≡ 1 [MOD p ^ 2] by rw [Nat.ModEq, k, Nat.mod_eq_of_lt (Nat.one_lt_pow (by norm_num) hp.one_lt)])
    (show 1 ≡ g ^ (p - 1) [MOD p ^ 2] by rw [Nat.ModEq, h, Nat.mod_eq_of_lt (Nat.one_lt_pow (by norm_num) hp.one_lt)])).symm
  have e := Nat.modEq_iff_dvd.mp e
  obtain ⟨c, hc⟩ := Polynomial.powAddExpansion (g : ℤ) p (p - 1)
  push_cast at e
  rw [hc] at e
  obtain ⟨b, hb⟩ := e
  have h1 : (p : ℤ) * (((p - 1 : ℕ) : ℤ) * (g : ℤ) ^ (p - 1 - 1)) = p * (p * (b - c)) := by linear_combination hb
  have h3 : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * (g : ℤ) ^ (p - 1 - 1) := ⟨b - c, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h1⟩
  have h4 : p ∣ (p - 1) * g ^ (p - 1 - 1) := by exact_mod_cast h3
  rcases (hp.dvd_mul).mp h4 with h5 | h5
  · have := Nat.le_of_dvd (by omega) h5; omega
  · exact hg (hp.dvd_of_dvd_pow h5)
/-- The number TypeTheory takes for a power of an odd prime is a primitive root below it. -/
theorem powerRoot_spec (p m : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : IsRoot (powerRoot (p ^ (m + 1))) (p ^ (m + 1)) ∧ powerRoot (p ^ (m + 1)) < p ^ (m + 1) := by
  have e1 : Nat.minFac (p ^ (m + 1)) = p := hp.pow_minFac (Nat.succ_ne_zero m)
  have e2 : exponent p (p ^ (m + 1)) = m + 1 := by rw [exponent, multiplicity_pow_self hp.ne_zero hp.prime.not_isUnit]
  obtain ⟨g1, g2, g3⟩ := rootFrom_prime p hp
  have hg : ¬ p ∣ rootFrom p 1 := fun h => by have := Nat.le_of_dvd g1 h; omega
  rw [powerRoot, e1, e2, lifted]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_right (fun a => absurd a.1 (by decide : ¬ 2 ≤ 1))]
    simp only [zero_add, pow_one]; exact ⟨g3, g2⟩
  have hle : p ^ 2 ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hp2 : p + p ≤ p ^ 2 := by have := hp.two_le; nlinarith
  by_cases h : rootFrom p 1 ^ (p - 1) % p ^ 2 = 1
  · rw [ite_eq_left ⟨(by omega : 2 ≤ m + 1), h⟩]
    refine ⟨root_lifts p _ m hp h2 ?_ (root_shift p _ hp hg h), by omega⟩
    rw [IsRoot, Nat.cast_add, ZMod.natCast_self, add_zero]; exact g3
  · rw [ite_eq_right fun a => h a.2]
    exact ⟨root_lifts p _ m hp h2 g3 h, by omega⟩
/-- An odd number has the same order modulo an odd z and modulo 2 z. -/
theorem root_double (r z : ℕ) (hz : z % 2 = 1) (hr : r % 2 = 1) (h : IsRoot r z) : IsRoot r (2 * z) := by
  have hc : Nat.Coprime 2 z := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hz)
  rw [IsRoot, Nat.totient_mul hc, Nat.totient_two, one_mul, ← h]
  refine order_eq_of_iff r r _ _ fun k => ?_
  have e : ∀ m : ℕ, (r : ZMod m) ^ k = 1 ↔ r ^ k ≡ 1 [MOD m] := fun m => by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rfl
  rw [e, e, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
  refine and_iff_right ?_
  have : _root_.Odd (r ^ k) := (Nat.odd_iff.mpr hr).pow
  exact Nat.odd_iff.mp this
theorem root_add (r z : ℕ) (h : IsRoot r z) : IsRoot (r + z) z := by rw [IsRoot, Nat.cast_add, ZMod.natCast_self, add_zero]; exact h
/-- Where n has a primitive root, primitiveRoot n is one, below n, and otherwise it is 0. -/
theorem primitiveRoot_root (n : ℕ) (h : Nat.le 1 n) : ((∃ g, IsRoot g n) → IsRoot (primitiveRoot n) n ∧ primitiveRoot n < n) ∧ ((¬ ∃ g, IsRoot g n) → primitiveRoot n = 0) := by
  have hn : 0 < n := h
  by_cases h2 : n = 2
  · subst h2; rw [primitiveRoot, ← rootOf_two 2 _ rfl]
    have : IsRoot 1 2 := by rw [IsRoot]; simp
    exact ⟨fun _ => ⟨this, by norm_num⟩, fun g => absurd ⟨1, this⟩ g⟩
  by_cases h4 : n = 4
  · subst h4; rw [primitiveRoot, ← rootOf_four 4 _ h2 rfl]
    have : IsRoot 3 4 := by
      rw [IsRoot, show Nat.totient 4 = 2 by decide]
      exact orderOf_eq_prime (by decide) (by decide)
    exact ⟨fun _ => ⟨this, by norm_num⟩, fun g => absurd ⟨3, this⟩ g⟩
  by_cases h1 : n = 1
  · subst h1
    have e : primitiveRoot 1 = 0 := by
      rw [primitiveRoot, ← rootOf_none 1 _ h2 h4 (by rw [mod_eq]; norm_num) fun a _ => ?_]
      rw [← halved_odd 1 (by rw [mod_eq]; norm_num)] at a; exact absurd a (by decide : ¬ 3 ≤ 1)
    rw [e]
    have : IsRoot 0 1 := by rw [IsRoot, Subsingleton.elim ((0 : ℕ) : ZMod 1) 1, orderOf_one]; simp
    exact ⟨fun _ => ⟨this, by norm_num⟩, fun g => absurd ⟨0, this⟩ g⟩
  have cyc := ZMod.isCyclic_units_iff n
  by_cases h0 : n % 4 = 0
  · have e : primitiveRoot n = 0 := by rw [primitiveRoot, ← rootOf_fours n _ h2 h4 (by rw [mod_eq]; exact h0)]
    refine ⟨fun ⟨g, hg⟩ => ?_, fun _ => e⟩
    rcases cyc.mp (root_cyclic n hn g hg) with a | a | a | a | ⟨p, m, _, ho, _, a | a⟩ <;> try omega
    · have := Nat.odd_iff.mp (ho.pow (n := m)); omega
    · have := Nat.odd_iff.mp (ho.pow (n := m)); omega
  by_cases hz : 3 ≤ halved n ∧ primePower (halved n)
  · -- the half is a power of an odd prime
    have hodd : halved n % 2 = 1 := by
      by_cases h5 : n % 2 = 0
      · rw [← halved_even n (by rw [mod_eq]; exact h5), quotient_eq]; omega
      · rw [← halved_odd n (by rw [mod_eq]; exact h5)]; omega
    obtain ⟨p, k, hp, hk, e⟩ := (isPrimePow_nat_iff _).mp hz.2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [← e, _root_.pow_succ] at hodd; omega
    obtain ⟨s1, s2⟩ := powerRoot_spec p m hp hp2
    rw [Nat.succ_eq_add_one] at e
    rw [e] at s1 s2
    have good : IsRoot (primitiveRoot n) n ∧ primitiveRoot n < n := by
      by_cases h5 : halved n = n
      · rw [primitiveRoot, ← rootOf_same n _ h2 h4 (by rw [mod_eq]; exact h0) hz.1 hz.2 h5]
        rw [h5] at s1 s2 ⊢; exact ⟨s1, s2⟩
      · have h6 : n % 2 = 0 := by
          by_contra g; exact h5 (halved_odd n (by rw [mod_eq]; exact g)).symm
        have h7 : n = 2 * halved n := by rw [← halved_even n (by rw [mod_eq]; exact h6), quotient_eq]; omega
        by_cases h8 : powerRoot (halved n) % 2 = 1
        · rw [primitiveRoot, ← rootOf_odd n _ h2 h4 (by rw [mod_eq]; exact h0) hz.1 hz.2 h5 (by rw [mod_eq]; exact h8)]
          refine ⟨?_, by omega⟩
          have := root_double _ _ hodd h8 s1
          rwa [← h7] at this
        · rw [primitiveRoot, ← rootOf_even n _ h2 h4 (by rw [mod_eq]; exact h0) hz.1 hz.2 h5 (by rw [mod_eq]; exact h8)]
          refine ⟨?_, by omega⟩
          have := root_double _ _ hodd (by omega) (root_add _ _ s1)
          rwa [← h7] at this
    exact ⟨fun _ => good, fun g => absurd ⟨_, good.1⟩ g⟩
  · have e : primitiveRoot n = 0 := by rw [primitiveRoot, ← rootOf_none n _ h2 h4 (by rw [mod_eq]; exact h0) fun a b => hz ⟨a, b⟩]
    refine ⟨fun ⟨g, hg⟩ => absurd ?_ hz, fun _ => e⟩
    rcases cyc.mp (root_cyclic n hn g hg) with a | a | a | a | ⟨p, m, hp, ho, hm, a⟩ <;> [omega; exact absurd a h1; exact absurd a h2; exact absurd a h4; skip]
    have h9 : halved n = p ^ m := by
      have ho' := Nat.odd_iff.mp (ho.pow (n := m))
      rcases a with a | a
      · rw [← halved_odd n (by rw [mod_eq]; omega), a]
      · rw [← halved_even n (by rw [mod_eq]; omega), quotient_eq]; omega
    have h10 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
    rw [h9]
    exact ⟨h10.trans (Nat.le_self_pow (by omega) p), hp.isPrimePow.pow (by omega)⟩
/-- The same about the number TypeTheory computes, in the words of rootFrom. -/
def RootOrZero (n r : ℕ) : Prop := ((∃ g, order (Int.ofNat g) n = Nat.totient n) → order (Int.ofNat r) n = Nat.totient n ∧ r < n) ∧ ((¬ ∃ g, order (Int.ofNat g) n = Nat.totient n) → r = 0)
theorem primitiveRoot_spec (n : ℕ) (h : Nat.le 1 n) : RootOrZero n (primitiveRoot n) := by
  simpa only [RootOrZero, order_nat, IsRoot] using primitiveRoot_root n h

end TypeTheory
