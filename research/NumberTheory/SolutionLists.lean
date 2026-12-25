/- IntegerPartitions, FrobeniusSolve and PowersRepresentations: lists of all solutions, in the order of lists of numbers. -/
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Lex
import SignedLists

namespace TypeTheory

/- Join and Map as TypeTheory has them. -/
noncomputable def joinedLists (l m : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) m (fun x _ r => x :: r) l
noncomputable def prefixed (a : ℕ) (l : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ r => (a :: x) :: r) l
theorem joinedLists_eq (l m : List (List ℕ)) : joinedLists l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, ← ih]; rfl
theorem prefixed_eq (a : ℕ) (l : List (List ℕ)) : prefixed a l = l.map (List.cons a) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, ← ih]; rfl
/-- The solutions f x of the rest after each first number a x, for x below i. -/
def branches (i : ℕ) (a : ℕ → ℕ) (f : ℕ → List (List ℕ)) : List (List ℕ) := (List.range i).flatMap fun x => (f x).map (List.cons (a x))
theorem branches_succ (i : ℕ) (a : ℕ → ℕ) (f : ℕ → List (List ℕ)) : joinedLists (branches i a f) (prefixed (a i) (f i)) = branches (i + 1) a f := by
  rw [joinedLists_eq, prefixed_eq, branches, branches, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem mem_branches (i : ℕ) (a : ℕ → ℕ) (f : ℕ → List (List ℕ)) (l : List ℕ) : l ∈ branches i a f ↔ ∃ x < i, ∃ r ∈ f x, a x :: r = l := by
  simp [branches]
theorem branches_sorted (i : ℕ) (a : ℕ → ℕ) (f : ℕ → List (List ℕ)) (h : ∀ x < i, (f x).Pairwise (· < ·)) (ha : ∀ x y, x < y → y < i → a x < a y) :
    (branches i a f).Pairwise (· < ·) := by
  rw [branches, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (h x (List.mem_range.mp hx)).imp fun hl => List.cons_lt_cons_iff.mpr (.inr ⟨rfl, hl⟩)
  · refine (List.pairwise_lt_range (n := i)).imp_of_mem fun {x y} _ hy hxy => ?_
    simp only [List.mem_map]
    rintro _ ⟨r, _, rfl⟩ _ ⟨s, _, rfl⟩
    exact List.cons_lt_cons_iff.mpr (.inl (ha x y hxy (List.mem_range.mp hy)))
theorem branches_sorted' (i : ℕ) (a : ℕ → ℕ) (f : ℕ → List (List ℕ)) (h : ∀ x < i, (f x).Pairwise (· > ·)) (ha : ∀ x y, x < y → y < i → a y < a x) :
    (branches i a f).Pairwise (· > ·) := by
  rw [branches, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (h x (List.mem_range.mp hx)).imp fun hl => List.cons_lt_cons_iff.mpr (.inr ⟨rfl, hl⟩)
  · refine (List.pairwise_lt_range (n := i)).imp_of_mem fun {x y} _ hy hxy => ?_
    simp only [List.mem_map]
    rintro _ ⟨r, _, rfl⟩ _ ⟨s, _, rfl⟩
    exact List.cons_lt_cons_iff.mpr (.inl (ha x y hxy (List.mem_range.mp hy)))

/- === IntegerPartitions === -/
def smaller (m k : ℕ) : ℕ := min m k
theorem smaller_left (m k : ℕ) (h : Nat.le m k) : m = smaller m k := (min_eq_left h).symm
theorem smaller_right (m k : ℕ) (h : ¬ Nat.le m k) : k = smaller m k := (min_eq_right (le_of_not_ge h)).symm
def partitionsWithin : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | j + 1, m, k => if m = 0 then [[]] else branches (min m k) (fun i => min m k - i) fun i => partitionsWithin j (m - (min m k - i)) (min m k - i)
def partitionBranches (j m c i : ℕ) : List (List ℕ) := branches i (fun i => c - i) fun i => partitionsWithin j (m - (c - i)) (c - i)
theorem partitionsWithin_zero (m k : ℕ) : [[]] = partitionsWithin 0 m k := rfl
theorem partitionsWithin_none (j m k : ℕ) (h : m = 0) : [[]] = partitionsWithin (j + 1) m k := by rw [partitionsWithin, ite_eq_left h]
theorem partitionsWithin_some (j m k : ℕ) (h : ¬ m = 0) : partitionBranches j m (smaller m k) (smaller m k) = partitionsWithin (j + 1) m k := by
  rw [partitionsWithin, ite_eq_right h]; rfl
theorem partitionBranches_zero (j m c : ℕ) : [] = partitionBranches j m c 0 := rfl
theorem partitionBranches_succ (j m c i : ℕ) :
    joinedLists (partitionBranches j m c i) (prefixed (Nat.sub c i) (partitionsWithin j (Nat.sub m (Nat.sub c i)) (Nat.sub c i))) = partitionBranches j m c (i + 1) :=
  branches_succ i _ _
theorem mem_partitionsWithin (t : ℕ) : ∀ m k, m ≤ t → ∀ l, l ∈ partitionsWithin t m k ↔ l.Pairwise (· ≥ ·) ∧ (∀ i ∈ l, 0 < i ∧ i ≤ k) ∧ l.sum = m := by
  have none : ∀ k (l : List ℕ), l = [] ↔ l.Pairwise (· ≥ ·) ∧ (∀ i ∈ l, 0 < i ∧ i ≤ k) ∧ l.sum = 0 := fun k l => by
    constructor
    · rintro rfl; simp
    · rintro ⟨_, h, hs⟩
      rcases l with _ | ⟨a, l⟩
      · rfl
      · have := (h a (by simp)).1; simp at hs; omega
  induction t with
  | zero => intro m k hm l; obtain rfl : m = 0 := by omega
            rw [partitionsWithin, List.mem_singleton]; exact none k l
  | succ t ih =>
    intro m k hm l
    rw [partitionsWithin]
    split_ifs with h0
    · subst h0; rw [List.mem_singleton]; exact none k l
    · rw [mem_branches]
      constructor
      · rintro ⟨x, hx, r, hr, rfl⟩
        rw [ih _ _ (by omega)] at hr
        obtain ⟨h1, h2, h3⟩ := hr
        refine ⟨List.pairwise_cons.mpr ⟨fun a ha => (h2 a ha).2, h1⟩, ?_, ?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · omega
          · have := h2 i hi; omega
        · rw [List.sum_cons, h3]; omega
      · rintro ⟨h1, h2, h3⟩
        rcases l with _ | ⟨a, r⟩
        · simp at h3; omega
        · have ha := h2 a (by simp)
          rw [List.sum_cons] at h3
          have hc := List.pairwise_cons.mp h1
          refine ⟨min m k - a, by omega, r, ?_, ?_⟩
          · rw [ih _ _ (by omega), show min m k - (min m k - a) = a by omega]
            exact ⟨hc.2, fun i hi => ⟨(h2 i (by simp [hi])).1, hc.1 i hi⟩, by omega⟩
          · rw [show min m k - (min m k - a) = a by omega]
theorem partitionsWithin_sorted (t : ℕ) : ∀ m k, (partitionsWithin t m k).Pairwise (· > ·) := by
  induction t with
  | zero => intro m k; exact List.pairwise_singleton _ _
  | succ t ih =>
    intro m k; rw [partitionsWithin]
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact branches_sorted' _ _ _ (fun x _ => ih _ _) fun x y h1 h2 => by omega
/-- The partitions of n, each from its largest part down, from the largest list down. -/
def partitionLists (n : ℕ) : List (List ℕ) := ((Finset.univ : Finset (Nat.Partition n)).image fun p => p.parts.sort (· ≥ ·)).sort (· ≥ ·)
theorem partitionLists_eq (n : ℕ) : partitionsWithin n n n = partitionLists n := by
  refine List.Pairwise.eq_of_mem_iff (partitionsWithin_sorted n n n) (Finset.sortedGT_sort _).pairwise fun l => ?_
  rw [mem_partitionsWithin n n n le_rfl, partitionLists, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨(l : Multiset ℕ), fun {i} hi => (h2 i (Multiset.mem_coe.mp hi)).1, by simpa using h3⟩, Finset.mem_univ _, ?_⟩
    exact List.Perm.eq_of_pairwise (fun a b _ _ h h' => le_antisymm h' h) (Multiset.pairwise_sort _ _) h1 (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  · rintro ⟨p, _, rfl⟩
    refine ⟨Multiset.pairwise_sort _ _, fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_sort] at hi
      exact ⟨p.parts_pos hi, by have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi; rwa [p.parts_sum] at this⟩
    · have := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·)); rwa [Multiset.sum_coe, p.parts_sum] at this
noncomputable def listLength (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ n => n + 1) l
theorem listLength_eq (l : List ℕ) : listLength l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, ← ih]; rfl
/-- Those of the lists which have at most k numbers. -/
def upToLength (k : ℕ) (l : List (List ℕ)) : List (List ℕ) := l.filter fun p => p.length ≤ k
theorem upToLength_nil (k : ℕ) : [] = upToLength k [] := rfl
theorem upToLength_yes (k : ℕ) (p : List ℕ) (l : List (List ℕ)) (h : Nat.le (listLength p) k) : p :: upToLength k l = upToLength k (p :: l) := by
  rw [listLength_eq] at h; exact (List.filter_cons_of_pos (by simpa using h)).symm
theorem upToLength_no (k : ℕ) (p : List ℕ) (l : List (List ℕ)) (h : ¬ Nat.le (listLength p) k) : upToLength k l = upToLength k (p :: l) := by
  rw [listLength_eq] at h; exact (List.filter_cons_of_neg (by simpa using h)).symm
/-- No lists for a negative number. -/
def fromZero (x : ℤ) (l : List (List ℕ)) : List (List ℕ) := if x < 0 then [] else l
theorem fromZero_negative (x : ℤ) (l : List (List ℕ)) (h : less x (Int.ofNat 0)) : [] = fromZero x l := (ite_eq_left (show x < 0 from h)).symm
theorem fromZero_nonnegative (x : ℤ) (l : List (List ℕ)) (h : ¬ less x (Int.ofNat 0)) : l = fromZero x l := (ite_eq_right (show ¬ x < 0 from h)).symm

/- === FrobeniusSolve === -/
def frobeniusSolve : List ℕ → ℕ → List (List ℕ)
  | [], m => if m = 0 then [[]] else []
  | a :: c, m => branches (m / a + 1) (fun x => x) fun x => frobeniusSolve c (m - a * x)
def frobeniusBranches (a : ℕ) (c : List ℕ) (m i : ℕ) : List (List ℕ) := branches i (fun x => x) fun x => frobeniusSolve c (m - a * x)
theorem frobenius_nil (m : ℕ) (h : m = 0) : [[]] = frobeniusSolve [] m := by rw [frobeniusSolve, ite_eq_left h]
theorem frobenius_none (m : ℕ) (h : ¬ m = 0) : [] = frobeniusSolve [] m := by rw [frobeniusSolve, ite_eq_right h]
theorem frobeniusBranches_zero (a : ℕ) (c : List ℕ) (m : ℕ) : [] = frobeniusBranches a c m 0 := rfl
theorem frobeniusBranches_succ (a : ℕ) (c : List ℕ) (m i : ℕ) :
    joinedLists (frobeniusBranches a c m i) (prefixed i (frobeniusSolve c (Nat.sub m (a * i)))) = frobeniusBranches a c m (i + 1) := branches_succ i _ _
theorem frobenius_cons (a : ℕ) (c : List ℕ) (m : ℕ) : frobeniusBranches a c m (quotient m a + 1) = frobeniusSolve (a :: c) m := by rw [quotient_eq]; rfl
def allPositive (c : List ℕ) : Prop := ∀ a ∈ c, 0 < a
/-- l is the sorted list of all x with c · x = m. -/
def FrobeniusSolutions (c : List ℕ) (m : ℕ) (l : List (List ℕ)) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ x, x ∈ l ↔ x.length = c.length ∧ (List.zipWith (· * ·) c x).sum = m
theorem frobenius_solutions (c : List ℕ) (m : ℕ) (hc : allPositive c) : FrobeniusSolutions c m (frobeniusSolve c m) := by
  induction c generalizing m with
  | nil =>
    rw [frobeniusSolve]
    split_ifs with h
    · refine ⟨List.pairwise_singleton _ _, fun x => ?_⟩
      rw [List.mem_singleton, List.length_nil, List.length_eq_zero_iff]; simp [h]
    · refine ⟨List.Pairwise.nil, fun x => ?_⟩
      simp; exact fun _ e => h e.symm
  | cons a c ih =>
    have ha : 0 < a := hc a (by simp)
    have hc' : allPositive c := fun b hb => hc b (by simp [hb])
    refine ⟨branches_sorted _ _ _ (fun x _ => (ih _ hc').1) fun x y h _ => h, fun l => ?_⟩
    rw [frobeniusSolve, mem_branches]
    constructor
    · rintro ⟨x, hx, r, hr, rfl⟩
      obtain ⟨h1, h2⟩ := ((ih _ hc').2 r).mp hr
      have hx' : a * x ≤ m := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp (by omega)
      refine ⟨by simp [h1], ?_⟩
      rw [List.zipWith_cons_cons, List.sum_cons, h2]; omega
    · rintro ⟨h1, h2⟩
      rcases l with _ | ⟨x, r⟩
      · simp at h1
      · rw [List.zipWith_cons_cons, List.sum_cons] at h2
        have hx : x ≤ m / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; omega)
        exact ⟨x, by omega, r, ((ih _ hc').2 r).mpr ⟨by simpa using h1, by omega⟩, rfl⟩

/- === PowersRepresentations === -/
def powersFrom (p : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, m, _ => if m = 0 then [[]] else []
  | j + 1, m, low => branches (m + 1 - low) (fun i => low + i) fun i => if (low + i) ^ p ≤ m then powersFrom p j (m - (low + i) ^ p) (low + i) else []
def powersBranches (p j m low i : ℕ) : List (List ℕ) := branches i (fun i => low + i) fun i => if (low + i) ^ p ≤ m then powersFrom p j (m - (low + i) ^ p) (low + i) else []
theorem powersFrom_nil (p m low : ℕ) (h : m = 0) : [[]] = powersFrom p 0 m low := by rw [powersFrom, ite_eq_left h]
theorem powersFrom_none (p m low : ℕ) (h : ¬ m = 0) : [] = powersFrom p 0 m low := by rw [powersFrom, ite_eq_right h]
theorem powersFrom_succ (p j m low : ℕ) : powersBranches p j m low (Nat.sub (m + 1) low) = powersFrom p (j + 1) m low := rfl
theorem powersBranches_zero (p j m low : ℕ) : [] = powersBranches p j m low 0 := rfl
theorem powersBranches_yes (p j m low i : ℕ) (h : Nat.le ((low + i) ^ p) m) :
    joinedLists (powersBranches p j m low i) (prefixed (low + i) (powersFrom p j (Nat.sub m ((low + i) ^ p)) (low + i))) = powersBranches p j m low (i + 1) := by
  rw [powersBranches, powersBranches, ← branches_succ, ite_eq_left (show (low + i) ^ p ≤ m from h)]; rfl
theorem powersBranches_no (p j m low i : ℕ) (h : ¬ Nat.le ((low + i) ^ p) m) : powersBranches p j m low i = powersBranches p j m low (i + 1) := by
  rw [powersBranches, powersBranches, ← branches_succ, ite_eq_right (show ¬ (low + i) ^ p ≤ m from h), joinedLists_eq, prefixed_eq, List.map_nil, List.append_nil]
theorem powersFrom_mem (p : ℕ) (hp : 1 ≤ p) (k : ℕ) : ∀ m low x, x ∈ powersFrom p k m low ↔
    x.length = k ∧ x.Pairwise (· ≤ ·) ∧ (∀ a ∈ x, low ≤ a) ∧ (x.map (· ^ p)).sum = m := by
  induction k with
  | zero =>
    intro m low x
    rw [powersFrom, List.length_eq_zero_iff]
    split_ifs with h
    · rw [List.mem_singleton]
      constructor
      · rintro rfl; simp [h]
      · exact fun a => a.1
    · constructor
      · intro a; simp at a
      · rintro ⟨rfl, _, _, a⟩; simp at a; omega
  | succ k ih =>
    intro m low x
    rw [powersFrom, mem_branches]
    constructor
    · rintro ⟨i, hi, r, hr, rfl⟩
      split_ifs at hr with h
      · obtain ⟨h1, h2, h3, h4⟩ := (ih _ _ _).mp hr
        refine ⟨by simp [h1], List.pairwise_cons.mpr ⟨h3, h2⟩, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · have := h3 a ha; omega
        · rw [List.map_cons, List.sum_cons, h4]; omega
      · simp at hr
    · rintro ⟨h1, h2, h3, h4⟩
      rcases x with _ | ⟨a, r⟩
      · simp at h1
      · have ha := h3 a (by simp)
        have hc := List.pairwise_cons.mp h2
        rw [List.map_cons, List.sum_cons] at h4
        have hap : a ≤ a ^ p := Nat.le_self_pow (by omega) a
        refine ⟨a - low, by omega, r, ?_, by congr 1; omega⟩
        rw [show low + (a - low) = a by omega, ite_eq_left (by omega)]
        exact (ih _ _ _).mpr ⟨by simpa using h1, hc.2, hc.1, by omega⟩
/-- l is the sorted list of all lists of k numbers, from the smallest up, whose p-th powers add up to n. -/
def PowerSums (n k p : ℕ) (l : List (List ℕ)) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ x, x ∈ l ↔ x.length = k ∧ x.Pairwise (· ≤ ·) ∧ (x.map (· ^ p)).sum = n
theorem powersFrom_sorted (p k : ℕ) : ∀ m low, (powersFrom p k m low).Pairwise (· < ·) := by
  induction k with
  | zero => intro m low; rw [powersFrom]; split_ifs <;> simp
  | succ k ih =>
    intro m low
    refine branches_sorted _ _ _ (fun i _ => ?_) fun x y h _ => by omega
    split_ifs
    · exact ih _ _
    · exact List.Pairwise.nil
theorem powers_all (n k p : ℕ) (hp : Nat.le 1 p) : PowerSums n k p (powersFrom p k n 0) :=
  ⟨powersFrom_sorted p k n 0, fun x => by rw [powersFrom_mem p hp]; simp⟩
/-- The same for the integer x. A negative one has no such lists. -/
def IntegerPowerSums (x : ℤ) (k p : ℕ) (l : List (List ℕ)) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ y, y ∈ l ↔ y.length = k ∧ y.Pairwise (· ≤ ·) ∧ (((y.map (· ^ p)).sum : ℕ) : ℤ) = x
theorem powers_integer (x : ℤ) (k p : ℕ) (l : List (List ℕ)) (h : PowerSums x.natAbs k p l) : IntegerPowerSums x k p (fromZero x l) := by
  rw [fromZero]
  split_ifs with hx
  · refine ⟨List.Pairwise.nil, fun y => ⟨fun a => by simp at a, fun ⟨_, _, a⟩ => ?_⟩⟩
    omega
  · refine ⟨h.1, fun y => (h.2 y).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)⟩
    omega

end TypeTheory
