namespace Sample

mutual
  theorem evenSide : ∀ n : Nat, 0 + n = n
    | 0 => by rfl
    | k + 1 => by exact congrArg Nat.succ (oddSide k)
  theorem oddSide : ∀ n : Nat, 0 + n = n
    | 0 => by rfl
    | k + 1 => by exact congrArg Nat.succ (evenSide k)
end

mutual
  theorem leftSide : ∀ n : Nat, 0 + n = n
    | 0 => by rfl
    | k + 1 => by exact congrArg Nat.succ (Eq.symm (rightSide k))
  theorem rightSide : ∀ n : Nat, n = 0 + n
    | 0 => by rfl
    | k + 1 => by exact congrArg Nat.succ (Eq.symm (leftSide k))
end

theorem directSelf (n : Nat) : 0 + n = n := by
  cases n with
  | zero => rfl
  | succ k => exact congrArg Nat.succ (directSelf k)

theorem directCases : ∀ n : Nat, 0 + n = n := by
  intro n
  cases n with
  | zero => rfl
  | succ k => exact congrArg Nat.succ (directCases k)

theorem termCases (n : Nat) : 0 + n = n :=
  match n with
  | 0 => by rfl
  | k + 1 => by exact congrArg Nat.succ (termCases k)

theorem match_coefficients (a : Nat) : ∃ k : Nat, k = k := by
  let rec count : Nat → Nat
    | 0 => a
    | n+1 => count n + 1
  have b := count a
  exact ⟨b, rfl⟩

theorem localWitness {α : Type u} (a : α) : Nonempty α := by
  let rec go : Nat → α
    | 0 => a
    | n+1 => go n
  exact ⟨go 3⟩

theorem indexed (n : Nat) : (⟨n, by exact Nat.lt_succ_self n⟩ : Fin (n+1)).val = n := by
  rfl

end Sample
