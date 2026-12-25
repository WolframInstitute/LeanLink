/- TypeTheory's FactorInteger, FiniteAbelianGroupCount and PrimitiveRootList: loops over the numbers to n that keep some of
them. The steps are stated with Mathlib's functions, and the Wolfram Language side follows the loop. -/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Partitions

namespace TypeTheory

noncomputable def appendedList (l : List (List ℕ)) (x : List ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [x] (fun a _ r => a :: r) l
theorem appendedList_eq (l : List (List ℕ)) (x : List ℕ) : appendedList l x = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, ← ih]; rfl
theorem one_le_of_ne (n : ℕ) (h : ¬ n = 0) : Nat.le 1 n := Nat.pos_of_ne_zero h
theorem one_le_of_lt (m n : ℕ) (h : Nat.le (m + 1) n) : Nat.le 1 n := Nat.le_trans (Nat.le_add_left 1 m) h
theorem one_le_of_not (n : ℕ) (h : ¬ Nat.le n 1) : Nat.le 1 n := by have h' : ¬ n ≤ 1 := h; show 1 ≤ n; omega

/- === FactorInteger === -/
/-- The primes that divide n, each with its exponent, in increasing order; 0 and 1 stand for themselves. -/
def factorPairs (n : ℕ) : List (List ℕ) := if n ≤ 1 then [[n, 1]] else (n.primeFactors.sort (· ≤ ·)).map fun p => [p, n.factorization p]
def primesTo (n m : ℕ) : List ℕ := ((List.range m).map (· + 1)).filter fun p => p.Prime ∧ p ∣ n
noncomputable def pairsTo (n m : ℕ) : List (List ℕ) := (primesTo n m).map fun p => [p, exponent p n]
theorem factorPairs_small (n : ℕ) (h : Nat.le n 1) : [[n, 1]] = factorPairs n := (ite_eq_left (show n ≤ 1 from h)).symm
theorem pairsTo_zero (n : ℕ) : [] = pairsTo n 0 := rfl
theorem pairsTo_yes (n d : ℕ) (h : mod n (d + 1) = 0) (hp : Nat.Prime (d + 1)) : appendedList (pairsTo n d) [d + 1, exponent (d + 1) n] = pairsTo n (d + 1) := by
  have h := (divisible_iff _ _).mp h
  rw [appendedList_eq]; simp [pairsTo, primesTo, List.range_succ, h, hp]
theorem pairsTo_composite (n d : ℕ) (hp : ¬ Nat.Prime (d + 1)) : pairsTo n d = pairsTo n (d + 1) := by
  simp [pairsTo, primesTo, List.range_succ, hp]
theorem pairsTo_no (n d : ℕ) (h : ¬ mod n (d + 1) = 0) : pairsTo n d = pairsTo n (d + 1) := by
  have h : ¬ d + 1 ∣ n := fun g => h ((divisible_iff n (d + 1)).mpr g)
  simp [pairsTo, primesTo, List.range_succ, h]
theorem exponent_eq (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) : exponent p n = n.factorization p := by
  have : NeZero n := ⟨hn⟩
  rw [exponent, Nat.multiplicity_eq_factorization hp]
theorem pairsTo_eq (n : ℕ) (hn : ¬ Nat.le n 1) : pairsTo n n = factorPairs n := by
  have hn' : ¬ n ≤ 1 := hn
  have hs : (primesTo n n).Pairwise (· < ·) := (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.succ_lt_succ h)).filter _
  have hf : (primesTo n n).toFinset = n.primeFactors := by
    ext d
    simp only [primesTo, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, Nat.mem_primeFactors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨d - 1, by have := h1.pos; have := Nat.le_of_dvd (by omega) h2; omega, by have := h1.pos; omega⟩, h1, h2⟩
  rw [factorPairs, ite_eq_right hn', ← hf, (List.toFinset_sort (· ≤ ·) (hs.imp Nat.ne_of_lt)).mpr (hs.imp Nat.le_of_lt), pairsTo]
  refine List.map_congr_left fun p hp => ?_
  rw [primesTo, List.mem_filter, decide_eq_true_eq] at hp
  rw [exponent_eq p n hp.2.1 (by omega)]

/- === FiniteAbelianGroupCount === -/
/-- For each prime p of n, the partitions of its exponent. -/
def abelianGroupCount (n : ℕ) : ℕ := if n = 0 then 0 else ∏ p ∈ n.primeFactors, partitionCount (n.factorization p)
noncomputable def groupsTo (n m : ℕ) : ℕ := ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, partitionCount (exponent p n)
theorem abelianGroupCount_zero (n : ℕ) (h : n = 0) : 0 = abelianGroupCount n := (ite_eq_left h).symm
theorem groupsTo_zero (n : ℕ) : 1 = groupsTo n 0 := by
  rw [groupsTo, Nat.zero_add, Finset.range_one, Finset.filter_singleton, ite_eq_right Nat.not_prime_zero, Finset.prod_empty]
theorem groupsTo_prime (n d : ℕ) (hp : Nat.Prime (d + 1)) : partitionCount (exponent (d + 1) n) * groupsTo n d = groupsTo n (d + 1) := by
  rw [groupsTo, groupsTo, Finset.range_add_one (n := d + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp)]
theorem groupsTo_composite (n d : ℕ) (hp : ¬ Nat.Prime (d + 1)) : groupsTo n d = groupsTo n (d + 1) := by
  rw [groupsTo, groupsTo, Finset.range_add_one (n := d + 1), Finset.filter_insert, ite_eq_right hp]
theorem groupsTo_eq (n : ℕ) (hn : ¬ n = 0) : groupsTo n n = abelianGroupCount n := by
  rw [abelianGroupCount, ite_eq_right hn, groupsTo]
  symm
  have e : ∀ p ∈ n.primeFactors, partitionCount (n.factorization p) = partitionCount (exponent p n) := fun p hp => by
    rw [exponent_eq p n (Nat.prime_of_mem_primeFactors hp) hn]
  rw [Finset.prod_congr rfl e]
  refine Finset.prod_subset (fun p hp => ?_) fun p hp h => ?_
  · rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  · have hp := (Finset.mem_filter.mp hp).2
    have h0 : ¬ p ∣ n := fun g => h (Nat.mem_primeFactors.mpr ⟨hp, g, hn⟩)
    rw [exponent_eq p n hp hn, Nat.factorization_eq_zero_of_not_dvd h0]; rfl

/- === PrimitiveRootList === -/
open Classical in
/-- The numbers from 1 below n whose powers are the invertible residues, in increasing order. -/
noncomputable def primitiveRootsOf (n : ℕ) : List ℕ := (List.range n).filter fun g => 1 ≤ g ∧ IsPrimitiveRoot (g : ZMod n) (Nat.totient n)
open Classical in
noncomputable def rootsTo (n m : ℕ) : List ℕ := ((List.range m).map (· + 1)).filter fun g => g < n ∧ IsPrimitiveRoot (g : ZMod n) (Nat.totient n)
theorem rootsTo_zero (n : ℕ) : [] = rootsTo n 0 := rfl
theorem root_iff (n g : ℕ) : order (Int.ofNat g) n = Nat.totient n ↔ IsPrimitiveRoot (g : ZMod n) (Nat.totient n) := by
  rw [IsPrimitiveRoot.iff_orderOf, order]
  show orderOf (((g : ℕ) : ℤ) : ZMod n) = _ ↔ _
  rw [Int.cast_natCast]
theorem rootsTo_yes (n g : ℕ) (h : Nat.le (g + 1 + 1) n) (e : order (Int.ofNat (g + 1)) n = Nat.totient n) : appended (rootsTo n g) (g + 1) = rootsTo n (g + 1) := by
  have h : g + 1 < n := h
  have e := (root_iff n (g + 1)).mp e
  push_cast at e
  rw [appended_eq]; simp [rootsTo, List.range_succ, h, e]
theorem rootsTo_no (n g : ℕ) (h : ¬ (Nat.le (g + 1 + 1) n ∧ order (Int.ofNat (g + 1)) n = Nat.totient n)) : rootsTo n g = rootsTo n (g + 1) := by
  have h : ¬ (g + 1 < n ∧ IsPrimitiveRoot ((g + 1 : ℕ) : ZMod n) (Nat.totient n)) := fun k => h ⟨k.1, (root_iff n (g + 1)).mpr k.2⟩
  push_cast at h
  simp only [rootsTo, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil]
  rw [List.filter_cons_of_neg (by simpa using h)]; simp
theorem rootsTo_eq (n : ℕ) : rootsTo n n = primitiveRootsOf n := by
  classical
  have hs : (rootsTo n n).Pairwise (· < ·) := (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.succ_lt_succ h)).filter _
  have ht : (primitiveRootsOf n).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h' (Nat.lt_asymm h)) hs ht ?_
  refine (List.perm_ext_iff_of_nodup (hs.imp Nat.ne_of_lt) (ht.imp Nat.ne_of_lt)).mpr fun a => ?_
  simp only [rootsTo, primitiveRootsOf, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, _, rfl⟩, h, h'⟩; exact ⟨h, by omega, h'⟩
  · rintro ⟨h, h1, h'⟩; exact ⟨⟨a - 1, by omega, by omega⟩, h, h'⟩

end TypeTheory
