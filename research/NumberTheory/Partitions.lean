/- TypeTheory's PartitionsP and PartitionsQ, transcribed, count Mathlib's Nat.Partition and its partitions into distinct
parts. Both count by the greatest part allowed. -/
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.SetTheory.Cardinal.Finite
import MoreFunctions

namespace TypeTheory

noncomputable def partitionsBelow (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq m 0))
    (fun i below m => Nat.rec (motive := fun _ => ℕ) (below m) (fun j s => s + below (Nat.sub m ((j + 1) * (i + 1)))) (quotient m (i + 1))) k
noncomputable def distinctPartitionsBelow (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq m 0))
    (fun i below m => below m + Bool.rec (motive := fun _ => ℕ) 0 (below (Nat.sub m (i + 1))) (Nat.beq (Nat.sub (i + 1) m) 0)) k

/-- The multisets of numbers from 1 to k with the sum m and the property d. -/
abbrev Below (d : Multiset ℕ → Prop) (k m : ℕ) := {s : Multiset ℕ // (∀ i ∈ s, 1 ≤ i ∧ i ≤ k) ∧ s.sum = m ∧ d s}
instance below_finite (d : Multiset ℕ → Prop) (k m : ℕ) : Finite (Below d k m) :=
  Finite.of_injective (fun s : Below d k m => (⟨s.1, fun h => (s.2.1 _ h).1, s.2.2.1⟩ : Nat.Partition m)) fun a b h => by
    apply Subtype.ext; exact congrArg Nat.Partition.parts h
theorem below_zero (d : Multiset ℕ → Prop) (hd : d 0) (m : ℕ) : Nat.card (Below d 0 m) = if m = 0 then 1 else 0 := by
  have e : ∀ s : Below d 0 m, s.1 = 0 := fun s => Multiset.eq_zero_of_forall_notMem fun i hi => by have := s.2.1 i hi; omega
  by_cases h : m = 0
  · rw [ite_eq_left h]; subst h
    have : Unique (Below d 0 0) := ⟨⟨⟨0, by simp, by simp, hd⟩⟩, fun s => Subtype.ext (e s)⟩
    exact Nat.card_unique
  · rw [ite_eq_right h]
    have : IsEmpty (Below d 0 m) := ⟨fun s => h (by have := s.2.2.1; rw [e s] at this; simpa using this.symm)⟩
    exact Nat.card_of_isEmpty
/-- A multiset either has k + 1, and then one of them can be taken away, or has only parts to k. -/
theorem below_succ (d d' : Multiset ℕ → Prop) (k m k' : ℕ)
    (hd : ∀ s : Multiset ℕ, (d ((k + 1) ::ₘ s) ∧ ∀ i ∈ s, 1 ≤ i ∧ i ≤ k + 1) ↔ (d' s ∧ ∀ i ∈ s, 1 ≤ i ∧ i ≤ k')) :
    Nat.card (Below d (k + 1) m) = Nat.card (Below d k m) + if k + 1 ≤ m then Nat.card (Below d' k' (m - (k + 1))) else 0 := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl fun s : Below d (k + 1) m => k + 1 ∉ s.1), Nat.card_sum]
  congr 1
  · refine Nat.card_congr ⟨fun s => ⟨s.1.1, fun i hi => ⟨(s.1.2.1 i hi).1, ?_⟩, s.1.2.2⟩, fun s => ⟨⟨s.1, fun i hi => ⟨(s.2.1 i hi).1, by have := (s.2.1 i hi).2; omega⟩, s.2.2⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · have h1 := (s.1.2.1 i hi).2
      have h2 : i ≠ k + 1 := fun h => s.2 (h ▸ hi)
      omega
    · intro h; have := (s.2.1 _ h).2; omega
  · have key : ∀ s : Multiset ℕ, k + 1 ∈ s → s.sum = m → k + 1 ≤ m := fun s h1 h2 => h2 ▸ Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ h1
    by_cases h : k + 1 ≤ m
    · rw [ite_eq_left h]
      refine Nat.card_congr ⟨fun s => ⟨s.1.1.erase (k + 1), ?_⟩, fun s => ⟨⟨(k + 1) ::ₘ s.1, ?_⟩, ?_⟩, fun s => ?_, fun s => ?_⟩
      · have hs := not_not.mp s.2
        have e := Multiset.cons_erase hs
        have h1 := (hd (s.1.1.erase (k + 1))).mp ⟨by rw [e]; exact s.1.2.2.2, fun i hi => s.1.2.1 i (Multiset.mem_of_mem_erase hi)⟩
        refine ⟨h1.2, ?_, h1.1⟩
        have h2 := s.1.2.2.1
        rw [← e, Multiset.sum_cons] at h2; omega
      · have h1 := (hd s.1).mpr ⟨s.2.2.2, s.2.1⟩
        refine ⟨fun i hi => ?_, ?_, h1.1⟩
        · rcases Multiset.mem_cons.mp hi with rfl | hi
          · omega
          · exact h1.2 i hi
        · rw [Multiset.sum_cons, s.2.2.1]; omega
      · exact not_not.mpr (Multiset.mem_cons_self _ _)
      · exact Subtype.ext (Subtype.ext (Multiset.cons_erase (not_not.mp s.2)))
      · exact Subtype.ext (Multiset.erase_cons_head _ _)
    · rw [ite_eq_right h]
      have : IsEmpty {s : Below d (k + 1) m // ¬ (k + 1 ∉ s.1)} := ⟨fun s => h (key s.1.1 (not_not.mp s.2) s.1.2.2.1)⟩
      exact Nat.card_of_isEmpty

theorem partitionsBelow_eq (k : ℕ) : ∀ m, partitionsBelow k m = Nat.card (Below (fun _ => True) k m) := by
  induction k with
  | zero => intro m; rw [below_zero _ trivial]; exact beq_rec m 0 0 1
  | succ k ih =>
    intro m
    have two : ∀ m, Nat.card (Below (fun _ => True) (k + 1) m) = Nat.card (Below (fun _ => True) k m) + if k + 1 ≤ m then Nat.card (Below (fun _ => True) (k + 1) (m - (k + 1))) else 0 :=
      fun m => below_succ _ _ k m (k + 1) fun s => Iff.rfl
    have sums : ∀ q m, q * (k + 1) ≤ m → m < (q + 1) * (k + 1) →
        Nat.rec (motive := fun _ => ℕ) (partitionsBelow k m) (fun j s => s + partitionsBelow k (Nat.sub m ((j + 1) * (k + 1)))) q = Nat.card (Below (fun _ => True) (k + 1) m) := by
      intro q
      induction q with
      | zero => intro m _ h; rw [two, ite_eq_right (by omega)]; exact ih m
      | succ q iq =>
        intro m h1 h2
        have h3 : (q + 1) * (k + 1) = q * (k + 1) + (k + 1) := by ring
        have h4 : (q + 1 + 1) * (k + 1) = (q + 1) * (k + 1) + (k + 1) := by ring
        rw [two, ite_eq_left (by omega), ← iq (m - (k + 1)) (by omega) (by omega), ← ih m]
        have shift : ∀ q, Nat.rec (motive := fun _ => ℕ) (partitionsBelow k m) (fun j s => s + partitionsBelow k (Nat.sub m ((j + 1) * (k + 1)))) (q + 1) =
            partitionsBelow k m + Nat.rec (motive := fun _ => ℕ) (partitionsBelow k (m - (k + 1))) (fun j s => s + partitionsBelow k (Nat.sub (m - (k + 1)) ((j + 1) * (k + 1)))) q := by
          intro q
          induction q with
          | zero => show partitionsBelow k m + partitionsBelow k (m - (0 + 1) * (k + 1)) = _; rw [Nat.zero_add, Nat.one_mul]; rfl
          | succ q is =>
            show Nat.rec (motive := fun _ => ℕ) (partitionsBelow k m) (fun j s => s + partitionsBelow k (Nat.sub m ((j + 1) * (k + 1)))) (q + 1) + partitionsBelow k (m - (q + 1 + 1) * (k + 1)) = _
            rw [is, Nat.add_assoc]
            show _ = partitionsBelow k m + (_ + partitionsBelow k (m - (k + 1) - (q + 1) * (k + 1)))
            rw [show m - (q + 1 + 1) * (k + 1) = m - (k + 1) - (q + 1) * (k + 1) by have : (q + 1 + 1) * (k + 1) = (k + 1) + (q + 1) * (k + 1) := by ring
                                                                                    omega]
        exact shift q
    show Nat.rec (motive := fun _ => ℕ) (partitionsBelow k m) (fun j s => s + partitionsBelow k (Nat.sub m ((j + 1) * (k + 1)))) (quotient m (k + 1)) = _
    rw [quotient_eq]
    exact sums _ m (Nat.div_mul_le_self m (k + 1)) (by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m (Nat.succ_pos k))
theorem distinctPartitionsBelow_eq (k : ℕ) : ∀ m, distinctPartitionsBelow k m = Nat.card (Below Multiset.Nodup k m) := by
  induction k with
  | zero => intro m; rw [below_zero _ Multiset.nodup_zero]; exact beq_rec m 0 0 1
  | succ k ih =>
    intro m
    show distinctPartitionsBelow k m + Bool.rec (motive := fun _ => ℕ) 0 (distinctPartitionsBelow k (Nat.sub m (k + 1))) (Nat.beq (Nat.sub (k + 1) m) 0) = _
    rw [beq_rec, below_succ _ Multiset.Nodup k m k, ih, ih]
    · congr 1
      by_cases h : k + 1 ≤ m
      · have h0 : Nat.sub (k + 1) m = 0 := Nat.sub_eq_zero_of_le h
        rw [ite_eq_left h, ite_eq_left h0]; rfl
      · have h0 : ¬ Nat.sub (k + 1) m = 0 := fun h' => h (Nat.le_of_sub_eq_zero h')
        rw [ite_eq_right h, ite_eq_right h0]
    · intro s; rw [Multiset.nodup_cons]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, fun i hi => ⟨(h3 i hi).1, by have := (h3 i hi).2; have : i ≠ k + 1 := fun h => h1 (h ▸ hi); omega⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun h => by have := (h2 _ h).2; omega, h1⟩, fun i hi => ⟨(h2 i hi).1, by have := (h2 i hi).2; omega⟩⟩
theorem below_self (d : Multiset ℕ → Prop) (n : ℕ) : Nat.card (Below d n n) = Nat.card {p : Nat.Partition n // d p.parts} :=
  Nat.card_congr ⟨fun s => ⟨⟨s.1, fun h => (s.2.1 _ h).1, s.2.2.1⟩, s.2.2.2⟩, fun p => ⟨p.1.parts, fun _ hi => ⟨p.1.parts_pos hi, p.1.le_of_mem_parts hi⟩, p.1.parts_sum, p.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- The number of partitions of n. -/
def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)
/-- The number of partitions of n into distinct parts. -/
def distinctPartitionCount (n : ℕ) : ℕ := (Nat.Partition.distincts n).card
theorem partitionsP_eq (n : ℕ) : partitionsBelow n n = partitionCount n := by
  rw [partitionsBelow_eq, below_self, partitionCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
theorem partitionsQ_eq (n : ℕ) : distinctPartitionsBelow n n = distinctPartitionCount n := by
  classical
  rw [distinctPartitionsBelow_eq, below_self, distinctPartitionCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

def integerPartitionCount (x : ℤ) : ℕ := if x < 0 then 0 else partitionCount x.natAbs
def integerDistinctPartitionCount (x : ℤ) : ℕ := if x < 0 then 0 else distinctPartitionCount x.natAbs
theorem integerPartitionCount_negative (x : ℤ) (h : less x (Int.ofNat 0)) : 0 = integerPartitionCount x := (ite_eq_left (show x < 0 from h)).symm
theorem integerPartitionCount_nonnegative (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : partitionCount x.natAbs = integerPartitionCount x := (ite_eq_right (show ¬ x < 0 from h)).symm
theorem integerDistinctPartitionCount_negative (x : ℤ) (h : less x (Int.ofNat 0)) : 0 = integerDistinctPartitionCount x := (ite_eq_left (show x < 0 from h)).symm
theorem integerDistinctPartitionCount_nonnegative (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : distinctPartitionCount x.natAbs = integerDistinctPartitionCount x := (ite_eq_right (show ¬ x < 0 from h)).symm

end TypeTheory
