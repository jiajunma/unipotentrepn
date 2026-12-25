import CombUnipotent.Orbit.Truncation

/-!
# Evaluation of the weak theta lifts used in Proposition 10.5

These evaluations use ILS.thetaLift, including its marked first row and
the genuine exponent. The function applied to a term may be a second lift.
-/

namespace BMSZ.Orbit.SYD

variable {E F : SYD} {X : ILS} {a p q : Signs} {γ : RootType} {n j : ℕ}

/-- The signature after increasing the lengths of all rows by one. -/
def base (E : SYD) : Signs :=
  ((sig E).1 + (fc E).2, (sig E).2 + (fc E).1)

theorem sig_cons (a : Signs) (E : SYD) : sig (a :: E) = a + base E := by
  ext <;> simp [sig, base, Nat.add_assoc]

theorem base_total (E : SYD) : (base E).1 + (base E).2 = (cols E).sum + rows E := by
  have := sig_total E
  have := fc_total E
  simp only [base]
  omega

theorem base_cons (a : Signs) (E : SYD) :
    base (a :: E) = sig E + eqPair (rows E + a.1 + a.2) := by
  have := fc_total E
  ext <;> simp [base, fc, sig, eqPair] <;> omega

theorem base_balanced (h : Typed (ordinary γ) E) (ho : oddFree (ordinary γ)) :
    (base E).1 = (base E).2 := h.free_difference ho

theorem sig_eq_of_cm (h : Typed (ordinary γ) E) (ho : oddFree (ordinary γ) = false) :
    sig E = eqPair (sig E).1 := Prod.ext rfl (h.balanced ho).symm

theorem base_eq_of_bd (h : Typed (ordinary γ) E) (ho : oddFree (ordinary γ)) :
    base E = eqPair (base E).1 := Prod.ext rfl (base_balanced h ho).symm

theorem add_sub (p q : Signs) : p + q - p = q :=
  Prod.ext (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _)

theorem le_add (p q : Signs) : p ≤ p + q :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem sub_add {p q : Signs} (hle : p ≤ q) : p + (q - p) = q :=
  Prod.ext (Nat.add_sub_of_le hle.1) (Nat.add_sub_of_le hle.2)

theorem sub_of_add {p q r : Signs} (he : p + q = r) : r - p = q := by
  rw [← he, add_sub]

theorem le_of_add {p q r : Signs} (he : p + q = r) : p ≤ r := by
  rw [← he]; exact le_add _ _

theorem eqPair_add (n j : ℕ) : eqPair (n+j) = eqPair n + eqPair j := rfl

/-- Exponent on the source of the orthogonal lift (9.31). -/
def orthTwist (γ : RootType) (p : Signs) : ℤ :=
  ((p.1 : ℤ) - p.2 + if γ = .D then 0 else 1) / 2

def runLift (X : ILS) (γ : RootType) (p : Signs) :=
  X.thetaLift γ p.1 p.2

theorem run_bd (ho : oddFree (ordinary γ)) (X : ILS) (p : Signs) :
    runLift X γ p =
      if base X.unmark ≤ p then
        [intPair (p - base X.unmark) :: X.charTwistCM (orthTwist γ p)]
      else [] := by
  have h₁ := unmark_sig X
  have h₂ := unmark_fc X
  have hc :
      ((p.1 : ℤ) - X.sign.1 - X.firstColSign.2 ≥ 0 ∧
       (p.2 : ℤ) - X.sign.2 - X.firstColSign.1 ≥ 0) ↔ base X.unmark ≤ p := by
    rw [h₁,h₂]
    change _ ↔ (base X.unmark).1 ≤ p.1 ∧ (base X.unmark).2 ≤ p.2
    simp only [base]; omega
  cases γ <;> simp only [ordinary, oddFree, Bool.false_eq_true] at ho
  all_goals
    simp only [runLift, ILS.thetaLift, ILS.thetaLift_CD, ILS.thetaLift_MB, ILS.augment, hc]
    split
    · rename_i h
      obtain ⟨hp,hq⟩ := h
      simp only [base] at hp hq
      simp only [List.cons.injEq, and_true, intPair, Prod.fst_sub, Prod.snd_sub,
        base, Prod.mk.injEq, h₁, h₂]
      simp [orthTwist]
      omega
    · rfl

noncomputable section

/-- Evaluate a lift against a subsequent operation on its marked terms. -/
def via (X : ILS) (γ : RootType) (p : Signs) (f : ILS → Cycle) : Cycle :=
  ((runLift X γ p).map f).sum

def weak (X : ILS) : Cycle := basis X.unmark

def twice (X : ILS) (γ : RootType) (p q : Signs) : Cycle :=
  via X γ p fun Y ↦ via Y γ.dualDescent q weak

def finishBD (p : Signs) (E : SYD) : Cycle :=
  if base E ≤ p then basis ((p - base E) :: E) else 0

theorem finishBD_add (he : base E + a = p) : finishBD p E = basis (a :: E) := by
  rw [finishBD, ite_eq_left (le_of_add he), sub_of_add he]

theorem via_bd (ho : oddFree (ordinary γ)) (X : ILS) (p : Signs) :
    via X γ p weak = finishBD p X.unmark := by
  rw [via, run_bd ho, finishBD]
  split <;> simp [weak, ILS.unmark_T]

theorem twice_cm (ho : oddFree (ordinary γ) = false) (X : ILS) (p q : Signs) :
    twice X γ p q = via X γ p (fun Y ↦ finishBD q Y.unmark) := by
  have hb : oddFree (ordinary γ.dualDescent) := by simp [ho]
  simp only [twice, via_bd hb]

theorem via_cm (ho : oddFree (ordinary γ) = false) (X : ILS) (n : ℕ) (f : SYD → Cycle) :
    via X γ (eqPair n) (fun Y ↦ f Y.unmark) =
      ((X.thetaLiftToCMTerms n).map (fun Y ↦ f Y.unmark)).sum := by
  cases γ <;> simp [ordinary, oddFree] at ho
  all_goals
    simp [via, runLift, eqPair, ILS.thetaLift, ILS.thetaLift_DC, ILS.thetaLift_BM,
      Function.comp_def, ILS.unmark_T]

/-- No truncation, including the case of a zero first pair. -/
theorem via_cm_standard (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark + eqPair j = eqPair n) (f : SYD → Cycle) :
    via X γ (eqPair n) (fun Y ↦ f Y.unmark) = f (eqPair j :: X.unmark) := by
  have h₁ : (n : ℤ) - X.sign.1 - X.firstColSign.2 = j := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  have h₂ : (n : ℤ) - X.sign.2 - X.firstColSign.1 = j := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  rw [via_cm ho]
  simp only [ILS.thetaLiftToCMTerms, h₁, h₂]
  simp [ILS.augment, absPair, eqPair]

/-- The boundary case in which the first column is short by one box
of each sign before truncation. The marked positivity test remains. -/
theorem via_cm_split (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark = eqPair (n+1)) (f : SYD → Cycle) :
    via X γ (eqPair n) (fun Y ↦ f Y.unmark) = markedSplit X f := by
  have h₁ : (n : ℤ) - X.sign.1 - X.firstColSign.2 = -1 := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  have h₂ : (n : ℤ) - X.sign.2 - X.firstColSign.1 = -1 := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  rw [via_cm ho]
  simp only [ILS.thetaLiftToCMTerms, h₁, h₂]
  cases X with
  | nil => simp [markedSplit, mark]
  | cons x X =>
    simp [markedSplit, mark, ILS.augment, remove, absPair]
    have hp : 0 < x.1 → (x.1-1).natAbs = x.1.natAbs - 1 := by omega
    have hq : 0 < x.2 → (x.2-1).natAbs = x.2.natAbs - 1 := by omega
    split_ifs <;> simp_all only [List.map_nil, List.sum_nil, List.map_cons,
      List.sum_cons, add_zero, zero_add, unmark_cons, absPair,
      Int.natAbs_zero]

theorem twice_bd_eq_zero (ho : oddFree (ordinary γ)) (h : ¬base X.unmark ≤ p)
    (q : Signs) : twice X γ p q = 0 := by
  rw [twice, via, run_bd ho, ite_eq_right h]
  rfl

/-- Every surviving first lift to B or D at a prescribed signature
adds a nonnegative pair, so both permitted one-box removals survive. -/
theorem twice_bd (ho : oddFree (ordinary γ)) (ha : base X.unmark + a = p)
    (he : sig X.unmark + eqPair (rows X.unmark + a.1 + a.2) = eqPair (n+1)) :
    twice X γ p (eqPair n) = signedSplit (a :: X.unmark) basis := by
  have hc : oddFree (ordinary γ.dualDescent) = false := by simp [ho]
  rw [twice, via, run_bd ho, ite_eq_left (le_of_add ha), sub_of_add ha,
    List.map_singleton, List.sum_singleton]
  let Y := intPair a :: X.charTwistCM (orthTwist γ p)
  have hh : ILS.unmark Y = a :: X.unmark := by simp [Y, ILS.unmark_T]
  have h₁ : base (ILS.unmark Y) = eqPair (n+1) := by rw [hh, base_cons, he]
  change via Y _ _ (fun Z ↦ basis Z.unmark) = _
  rw [via_cm_split hc h₁, markedSplit, hh]
  by_cases h : 0 < a.1 <;> by_cases g : 0 < a.2 <;> simp [signedSplit, mark, Y, intPair, h,g]

theorem twice_cm_standard (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark + eqPair j = eqPair n) (q : Signs) :
    twice X γ (eqPair n) q = finishBD q (eqPair j :: X.unmark) := by
  rw [twice_cm ho, via_cm_standard ho he]

theorem twice_cm_split (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark = eqPair (n+1)) (q : Signs) :
    twice X γ (eqPair n) q + twice (X.twistBD (-1) (-1)) γ (eqPair n) q =
    signedSplit X.unmark (finishBD q) := by
  rw [twice_cm ho, twice_cm ho, via_cm_split ho he, via_cm_split ho (by rwa [unmark_det]),
    split_det]

/-- Used in the split term with k = c₁(E)-1. -/
theorem finishBD_remove {k : ℕ} (ha : a ≤ hd E) (hu : rows E = k + (a.1 + a.2)) :
    finishBD (sig E + eqPair k) ((0,0) :: remove E a) =
      basis (a :: (0,0) :: remove E a) := by
  apply finishBD_add
  have hr := remove_rows ha
  rw [base_cons, add_right_comm, remove_sig ha, show rows (remove E a) + 0 + 0 = k by omega]

end
end BMSZ.Orbit.SYD
