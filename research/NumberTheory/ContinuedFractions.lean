/- ContinuedFraction, Convergents and FromContinuedFraction, with Mathlib's continued fractions. -/
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Data.Rat.Floor
import SolutionLists
import RationalRounding

namespace TypeTheory
open GenContFract

/- === the terms === -/
def rationalZero (x : ℚ) : Prop := x = 0
/-- x less its floor, as TypeTheory computes it. -/
def overFloor (x : ℚ) : ℚ := Rat.add x (Rat.neg (Rat.ofInt (floor x)))
theorem overFloor_eq (x : ℚ) : overFloor x = Int.fract x := by
  show x + -((⌊x⌋ : ℤ) : ℚ) = _; rw [← sub_eq_add_neg]; rfl
/-- The first count integer parts that Mathlib computes for x. -/
def partialQuotients (count : ℕ) (x : ℚ) : List ℤ := (List.range count).filterMap fun i => (IntFractPair.stream x i).map (·.b)
theorem partialQuotients_zero (x : ℚ) : [] = partialQuotients 0 x := rfl
theorem partialQuotients_cons (k : ℕ) (x : ℚ) : partialQuotients (k + 1) x = ⌊x⌋ :: (List.range k).filterMap fun i => (IntFractPair.stream x (i + 1)).map (·.b) := by
  rw [partialQuotients, List.range_succ_eq_map, List.filterMap_cons_some (b := ⌊x⌋) (by rfl), List.filterMap_map]; rfl
theorem stream_of_fract_zero (x : ℚ) (h : Int.fract x = 0) (n : ℕ) : IntFractPair.stream x (n + 1) = none := by
  have : x = ((⌊x⌋ : ℤ) : ℚ) := by have := Int.floor_add_fract x; rw [h, add_zero] at this; exact this.symm
  rw [this]; exact IntFractPair.stream_succ_of_int _ n
theorem partialQuotients_last (k : ℕ) (x : ℚ) (h : overFloor x = Rat.ofInt (Int.ofNat 0)) : [floor x] = partialQuotients (k + 1) x := by
  have h' : Int.fract x = 0 := by rw [← overFloor_eq, h]; rfl
  rw [partialQuotients_cons]
  simp only [stream_of_fract_zero x h', Option.map_none]
  rw [List.filterMap_eq_nil_iff.mpr fun _ _ => rfl]; rfl
theorem partialQuotients_next (k : ℕ) (x : ℚ) (h : ¬ overFloor x = Rat.ofInt (Int.ofNat 0)) :
    floor x :: partialQuotients k (Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (overFloor x))) = partialQuotients (k + 1) x := by
  have h' : Int.fract x ≠ 0 := fun e => h (by rw [overFloor_eq, e]; rfl)
  have e : Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (overFloor x)) = (Int.fract x)⁻¹ := by
    rw [overFloor_eq]; exact one_mul (Int.fract x)⁻¹
  rw [e, partialQuotients_cons]
  simp only [IntFractPair.stream_succ h']; rfl
theorem partialQuotients_get (c : ℕ) : ∀ (x : ℚ) (i : ℕ), (partialQuotients c x)[i]? = if i < c then (IntFractPair.stream x i).map (·.b) else none := by
  induction c with
  | zero => intro x i; rfl
  | succ c ih =>
    intro x i
    by_cases h : Int.fract x = 0
    · rw [← partialQuotients_last c x (by rw [overFloor_eq, h]; rfl)]
      rcases i with _ | i
      · rfl
      · rw [stream_of_fract_zero x h]; simp
    · have h2 := partialQuotients_next c x (fun e => h (by rw [← overFloor_eq, e]; rfl))
      have e : Rat.mul (Rat.ofInt (Int.ofNat 1)) (Rat.inv (overFloor x)) = (Int.fract x)⁻¹ := by
        rw [overFloor_eq]; exact one_mul (Int.fract x)⁻¹
      rw [e] at h2
      rw [← h2]
      rcases i with _ | i
      · rfl
      · rw [List.getElem?_cons_succ, ih, IntFractPair.stream_succ h]; simp
/-- The computation ends before the denominator of x: with each step the denominator goes down. -/
theorem stream_end (d : ℕ) : ∀ x : ℚ, x.den ≤ d → IntFractPair.stream x d = none := by
  induction d with
  | zero => intro x h; have := x.den_pos; omega
  | succ d ih =>
    intro x h
    by_cases h0 : Int.fract x = 0
    · exact stream_of_fract_zero x h0 d
    · rw [IntFractPair.stream_succ h0]
      apply ih
      have hp : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h0)
      have hd : (Int.fract x).den = x.den := by
        have : Int.fract x = x - ((⌊x⌋ : ℤ) : ℚ) := rfl
        rw [this, Rat.sub_intCast_den]
      have hn : (Int.fract x).num < (Int.fract x).den := by
        have h1 := Rat.num_lt_succ_floor_mul_den (Int.fract x)
        rwa [Int.floor_fract, zero_add, one_mul] at h1
      have hnp := Rat.num_pos.mpr hp
      have : ((Int.fract x)⁻¹).den = (Int.fract x).num.natAbs := by
        rw [Rat.den_inv, ite_eq_right hnp.ne']
      omega
theorem stream_none (x : ℚ) (n : ℕ) (h : IntFractPair.stream x n = none) : ∀ m, n ≤ m → IntFractPair.stream x m = none :=
  fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact IntFractPair.stream_isSeq x ih

/- === the sign === -/
def negatedIntegers (l : List ℤ) : List ℤ := l.map fun a => -a
theorem negatedIntegers_nil : [] = negatedIntegers [] := rfl
theorem negatedIntegers_cons (a : ℤ) (l : List ℤ) : Int.neg a :: negatedIntegers l = negatedIntegers (a :: l) := rfl
/-- At most count terms of the continued fraction of x; those of -x negated, for a negative x. -/
def continuedFractionTo (count : ℕ) (x : ℚ) : List ℤ := if x < 0 then negatedIntegers (partialQuotients count (-x)) else partialQuotients count x
theorem continuedFractionTo_negative (c : ℕ) (x : ℚ) (h : rationalLess x (Rat.ofInt (Int.ofNat 0))) :
    negatedIntegers (partialQuotients c (Rat.neg x)) = continuedFractionTo c x := (ite_eq_left (show x < 0 from h)).symm
theorem continuedFractionTo_nonnegative (c : ℕ) (x : ℚ) (h : ¬ rationalLess x (Rat.ofInt (Int.ofNat 0))) :
    partialQuotients c x = continuedFractionTo c x := (ite_eq_right (show ¬ x < 0 from h)).symm
def signed {α : Type} [Neg α] (x : ℚ) (a : α) : α := if x < 0 then -a else a
/-- l is the whole continued fraction of x: its i-th term is the i-th integer part Mathlib computes for |x|, with the sign
of x, and it ends where they end. -/
def IsContinuedFraction (x : ℚ) (l : List ℤ) : Prop := ∀ i, l[i]? = (IntFractPair.stream |x| i).map fun p => signed x p.b
theorem partialQuotients_all (x : ℚ) (i : ℕ) : (partialQuotients (x.den + 1) x)[i]? = (IntFractPair.stream x i).map (·.b) := by
  rw [partialQuotients_get]
  split_ifs with h
  · rfl
  · rw [stream_none x x.den (stream_end x.den x le_rfl) i (by omega)]; rfl
theorem continuedFraction_all (x : ℚ) : IsContinuedFraction x (continuedFractionTo (x.den + 1) x) := by
  intro i
  rw [continuedFractionTo]
  by_cases h : x < 0
  · rw [ite_eq_left h, negatedIntegers, List.getElem?_map, show x.den = (-x).den from (Rat.neg_den x).symm, partialQuotients_all, abs_of_neg h, Option.map_map]
    congr 1; funext p; exact (ite_eq_left h).symm
  · rw [ite_eq_right h, partialQuotients_all, abs_of_nonneg (not_lt.mp h)]
    congr 1; funext p; exact (ite_eq_right h).symm

/- === convergents === -/
/-- The regular continued fraction with the terms of l. -/
def fractionOf (l : List ℚ) : GenContFract ℚ := ⟨l.headD 0, Stream'.Seq.ofList (l.tail.map fun b => ⟨1, b⟩)⟩
def convergentsFrom : List ℚ → ℚ → ℚ → ℚ → ℚ → List ℚ
  | [], _, _, _, _ => []
  | a :: l, p, p', q, q' => (a * p + p') * (a * q + q')⁻¹ :: convergentsFrom l (a * p + p') p (a * q + q') q
theorem convergentsFrom_nil (p p' q q' : ℚ) : [] = convergentsFrom [] p p' q q' := rfl
theorem convergentsFrom_cons (a : ℚ) (l : List ℚ) (p p' q q' : ℚ) :
    Rat.mul (Rat.add (Rat.mul a p) p') (Rat.inv (Rat.add (Rat.mul a q) q')) :: convergentsFrom l (Rat.add (Rat.mul a p) p') p (Rat.add (Rat.mul a q) q') q
      = convergentsFrom (a :: l) p p' q q' := rfl
theorem convergentsFrom_eq (g : GenContFract ℚ) (l : List ℚ) : ∀ n, (∀ i b, l[i]? = some b → g.s.get? (n + i) = some ⟨1, b⟩) →
    convergentsFrom l (g.contsAux (n + 1)).a (g.contsAux n).a (g.contsAux (n + 1)).b (g.contsAux n).b = (List.range l.length).map fun i => g.convs (n + 1 + i) := by
  induction l with
  | nil => intro n _; rfl
  | cons b l ih =>
    intro n h
    have h0 := contsAux_recurrence (h 0 b rfl) rfl rfl
    rw [Nat.add_zero] at h0
    have ha : b * (g.contsAux (n + 1)).a + (g.contsAux n).a = (g.contsAux (n + 2)).a := by rw [h0]; simp
    have hb : b * (g.contsAux (n + 1)).b + (g.contsAux n).b = (g.contsAux (n + 2)).b := by rw [h0]; simp
    rw [convergentsFrom, ha, hb, ih (n + 1) fun i c hc => by rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1) c hc]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => ?_)
    · rw [conv_eq_conts_a_div_conts_b, nth_cont_eq_succ_nth_contAux, div_eq_mul_inv]
    · show g.convs _ = g.convs _; congr 1; omega
/-- The convergents of the fraction with the terms of l. -/
def convergentsOf (l : List ℚ) : List ℚ := (List.range l.length).map fun i => (fractionOf l).convs i
theorem convergentsFrom_first (g : GenContFract ℚ) (l : List ℚ) (h : ∀ i b, l[i]? = some b → g.s.get? i = some ⟨1, b⟩) :
    convergentsFrom (g.h :: l) 1 0 0 1 = (List.range (l.length + 1)).map (fun i => g.convs i) := by
  have e := convergentsFrom_eq g l 0 (by simpa using h)
  rw [zeroth_contAux_eq_one_zero, first_contAux_eq_h_one] at e
  rw [convergentsFrom, List.range_succ_eq_map, List.map_cons, zeroth_conv_eq_h, List.map_map]
  simp only [mul_one, add_zero, mul_zero, zero_add, inv_one]
  rw [e]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  show g.convs _ = g.convs _; congr 1; omega
theorem convergentsOf_eq (l : List ℚ) : convergentsFrom l (Rat.ofInt (Int.ofNat 1)) (Rat.ofInt (Int.ofNat 0)) (Rat.ofInt (Int.ofNat 0)) (Rat.ofInt (Int.ofNat 1)) = convergentsOf l := by
  show convergentsFrom l 1 0 0 1 = _
  rcases l with _ | ⟨a, l⟩
  · rfl
  · refine convergentsFrom_first (fractionOf (a :: l)) l fun i b h => ?_
    show (Stream'.Seq.ofList (l.map fun b => (⟨1, b⟩ : Pair ℚ))).get? i = _
    rw [Stream'.Seq.ofList_get?, List.getElem?_map, h]; rfl
def rationals (l : List ℤ) : List ℚ := l.map fun a : ℤ => (a : ℚ)
theorem rationals_nil : [] = rationals [] := rfl
theorem rationals_cons (a : ℤ) (l : List ℤ) : Rat.ofInt a :: rationals l = rationals (a :: l) := rfl

/- === convergents of a rational === -/
def convergentsUpTo (count : ℕ) (x : ℚ) : List ℚ := (List.range (partialQuotients count x).length).map fun i => (GenContFract.of x).convs i
theorem convergents_positive (c : ℕ) (x : ℚ) : convergentsFrom (rationals (partialQuotients c x)) 1 0 0 1 = convergentsUpTo c x := by
  rcases c with _ | c
  · rfl
  · rw [convergentsUpTo]
    have hc := partialQuotients_cons c x
    set t := (List.range c).filterMap fun i => (IntFractPair.stream x (i + 1)).map (·.b) with ht
    rw [hc, List.length_cons, rationals, List.map_cons, ← of_h_eq_floor, ← List.length_map (as := t) (fun a : ℤ => (a : ℚ))]
    refine convergentsFrom_first (GenContFract.of x) _ fun i b h => ?_
    rw [List.getElem?_map] at h
    have h2 := partialQuotients_get (c + 1) x (i + 1)
    rw [hc, List.getElem?_cons_succ] at h2
    rw [h2] at h
    split_ifs at h with hi
    · rcases hs : IntFractPair.stream x (i + 1) with _ | p
      · rw [hs] at h; simp at h
      · rw [hs] at h
        rw [get?_of_eq_some_of_succ_get?_intFractPair_stream hs]
        simp at h; rw [h]
    · simp at h
theorem convergents_signs (l : List ℚ) : ∀ p p' q q' : ℚ,
    convergentsFrom (l.map fun a => -a) p (-p') (-q) q' = (convergentsFrom l p p' q q').map (fun a => -a) ∧
    convergentsFrom (l.map fun a => -a) (-p) p' q (-q') = (convergentsFrom l p p' q q').map (fun a => -a) := by
  induction l with
  | nil => intro _ _ _ _; exact ⟨rfl, rfl⟩
  | cons a l ih =>
    intro p p' q q'
    have h := ih (a * p + p') p (a * q + q') q
    rw [List.map_cons, convergentsFrom, convergentsFrom, convergentsFrom, List.map_cons]
    constructor
    · rw [show -a * p + -p' = -(a * p + p') by ring, show -a * -q + q' = a * q + q' by ring, h.2, neg_mul]
    · rw [show -a * -p + p' = a * p + p' by ring, show -a * q + -q' = -(a * q + q') by ring, h.1, inv_neg, mul_neg]
/-- At most count convergents of x, those of -x negated for a negative x. -/
def convergentsTo (count : ℕ) (x : ℚ) : List ℚ := if x < 0 then (convergentsUpTo count (-x)).map (fun a => -a) else convergentsUpTo count x
theorem convergentsTo_eq (c : ℕ) (x : ℚ) : convergentsOf (rationals (continuedFractionTo c x)) = convergentsTo c x := by
  rw [← convergentsOf_eq]
  show convergentsFrom _ 1 0 0 1 = _
  rw [continuedFractionTo, convergentsTo]
  split_ifs with h
  · rw [← convergents_positive]
    have e : rationals (negatedIntegers (partialQuotients c (-x))) = (rationals (partialQuotients c (-x))).map fun a => -a := by
      simp [rationals, negatedIntegers, Function.comp_def]
    have := (convergents_signs (rationals (partialQuotients c (-x))) 1 0 0 1).1
    rw [neg_zero] at this
    rw [e, this]
  · exact convergents_positive c x
/-- l is the list of all convergents of x: its i-th member is Mathlib's i-th convergent of |x|, with the sign of x, and it
ends where the terms of the fraction end. -/
def IsConvergents (x : ℚ) (l : List ℚ) : Prop :=
  ∀ i, l[i]? = (IntFractPair.stream |x| i).map fun _ => signed x ((GenContFract.of |x|).convs i)
theorem convergentsUpTo_all (x : ℚ) (i : ℕ) : (convergentsUpTo (x.den + 1) x)[i]? = (IntFractPair.stream x i).map fun _ => (GenContFract.of x).convs i := by
  have h := partialQuotients_all x i
  rw [convergentsUpTo, List.getElem?_map]
  rcases hs : IntFractPair.stream x i with _ | p
  · rw [hs] at h
    rw [List.getElem?_eq_none (by simpa using List.getElem?_eq_none_iff.mp h)]; rfl
  · rw [hs] at h
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem?_range hl]; rfl
theorem convergents_all (x : ℚ) : IsConvergents x (convergentsTo (x.den + 1) x) := by
  intro i
  rw [convergentsTo]
  by_cases h : x < 0
  · rw [ite_eq_left h, List.getElem?_map, show x.den = (-x).den from (Rat.neg_den x).symm, convergentsUpTo_all, abs_of_neg h, Option.map_map]
    congr 1; funext p; exact (ite_eq_left h).symm
  · rw [ite_eq_right h, convergentsUpTo_all, abs_of_nonneg (not_lt.mp h)]
    congr 1; funext p; exact (ite_eq_right h).symm

/- === FromContinuedFraction === -/
/-- The numerator and the denominator, computed from the last term. -/
def lastNumerator : List ℤ → ℤ
  | [] => 1
  | [a] => a
  | a :: b :: l => a * lastNumerator (b :: l) + lastNumerator l
def lastDenominator : List ℤ → ℤ
  | [] => 0
  | _ :: l => lastNumerator l
theorem numerator_nil : Int.ofNat 1 = lastNumerator [] := rfl
theorem denominator_nil : Int.ofNat 0 = lastDenominator [] := rfl
theorem numerator_cons (a : ℤ) (l : List ℤ) : Int.add (Int.mul a (lastNumerator l)) (lastDenominator l) = lastNumerator (a :: l) := by
  rcases l with _ | ⟨b, l⟩
  · show a * 1 + 0 = a; ring
  · rfl
theorem denominator_cons (a : ℤ) (l : List ℤ) : lastNumerator l = lastDenominator (a :: l) := rfl
/-- The value of the fraction with the terms of l: its last convergent. -/
def fractionValue (l : List ℤ) : ℚ := (fractionOf (rationals l)).convs (l.length - 1)
theorem conts_last (g : GenContFract ℚ) (l : List ℤ) : ∀ n, (∀ (i : ℕ) (b : ℤ), l[i]? = some b → g.s.get? (n + i) = some ⟨1, (b : ℚ)⟩) →
    (g.contsAux (n + 1 + l.length)).a = lastNumerator l * (g.contsAux (n + 1)).a + lastDenominator l * (g.contsAux n).a ∧
    (g.contsAux (n + 1 + l.length)).b = lastNumerator l * (g.contsAux (n + 1)).b + lastDenominator l * (g.contsAux n).b := by
  induction l with
  | nil => intro n _; simp [lastNumerator, lastDenominator]
  | cons b l ih =>
    intro n h
    have h0 := contsAux_recurrence (h 0 b rfl) rfl rfl
    rw [Nat.add_zero] at h0
    have hi := ih (n + 1) fun i c hc => by rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1) c hc
    rw [← numerator_cons, ← denominator_cons b l, List.length_cons, show n + 1 + (l.length + 1) = n + 1 + 1 + l.length by omega, hi.1, hi.2, h0]
    constructor
    · show _ = ((b * lastNumerator l + lastDenominator l : ℤ) : ℚ) * _ + _; push_cast; ring_nf
    · show _ = ((b * lastNumerator l + lastDenominator l : ℤ) : ℚ) * _ + _; push_cast; ring_nf
theorem fractionValue_eq (l : List ℤ) : Rat.mul (Rat.ofInt (lastNumerator l)) (Rat.inv (Rat.ofInt (lastDenominator l))) = fractionValue l := by
  show ((lastNumerator l : ℤ) : ℚ) * ((lastDenominator l : ℤ) : ℚ)⁻¹ = _
  rcases l with _ | ⟨a, l⟩
  · rw [fractionValue, List.length_nil, zeroth_conv_eq_h]; simp [lastNumerator, lastDenominator, fractionOf, rationals]
  · have h := conts_last (fractionOf (rationals (a :: l))) l 0 fun i b h => by
      show (Stream'.Seq.ofList ((rationals l).map fun b => (⟨1, b⟩ : Pair ℚ))).get? _ = _
      rw [Stream'.Seq.ofList_get?, List.getElem?_map, rationals, List.getElem?_map, Nat.zero_add, h]; rfl
    rw [fractionValue, conv_eq_conts_a_div_conts_b, nth_cont_eq_succ_nth_contAux, List.length_cons, show l.length + 1 - 1 + 1 = 0 + 1 + l.length by omega, h.1, h.2,
      first_contAux_eq_h_one, zeroth_contAux_eq_one_zero, div_eq_mul_inv, ← numerator_cons, ← denominator_cons a l]
    show ((a * lastNumerator l + lastDenominator l : ℤ) : ℚ) * _ = (_ * (a : ℚ) + _ * 1) * (_ * 1 + _ * 0)⁻¹
    push_cast; congr 1 <;> ring_nf

end TypeTheory
