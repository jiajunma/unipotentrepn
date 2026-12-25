import CombUnipotent.Orbit.InductionCycle

/-!
# Truncation and forgetting marks

Equation (9.29) is a separate rule for signed diagrams. Truncation
by a nonnegative pair in (9.26) can detect a character in the first
row. The two single-box truncations needed in Proposition 10.5(b)
become the unsigned rule after summing the two determinant twists.
-/

namespace BMSZ.Orbit.SYD

variable {E F : SYD} {X : ILS} {a r : Signs}

def intPair (a : Signs) : ℤ × ℤ := (a.1,a.2)

def absPair (a : ℤ × ℤ) : Signs := (a.1.natAbs,a.2.natAbs)

def mark (X : ILS) := X.getD 0 (0,0)

@[simp] theorem abs_int (a : Signs) : absPair (intPair a) = a := by
  simp only [absPair, intPair, Int.natAbs_natCast]

@[simp] theorem unmark_cons (a : ℤ × ℤ) (X : ILS) :
    ILS.unmark (a :: X) = absPair a :: X.unmark := rfl

@[simp] theorem abs_mark (X : ILS) : absPair (mark X) = hd X.unmark := by
  cases X <;> rfl

theorem point_pad (E : SYD) : point (hd E :: E.tail) = point E := by
  apply point_eq.mpr
  rintro (_|i)
  · rfl
  · rw [value_succ, value_succ]; rfl

/-- Unsigned truncation of the length-one group, with a padded entry. -/
def remove (E : SYD) (a : Signs) := (hd E - a) :: E.tail

theorem remove_zero (E : SYD) : point (remove E (0,0)) = point E := by
  rw [remove, show hd E - (0,0) = hd E from Prod.ext (Nat.sub_zero _) (Nat.sub_zero _)]
  exact point_pad E

theorem remove_rows (ha : a ≤ hd E) :
    rows (remove E a) + a.1 + a.2 = rows E := by
  have he := rows_split E
  obtain ⟨h₁,h₂⟩ := ha
  simp only [remove, rows, Prod.fst_sub, Prod.snd_sub]
  omega

theorem remove_sig (ha : a ≤ hd E) :
    sig (remove E a) + a = sig E := by
  obtain ⟨h₁,h₂⟩ := ha
  rw [sig_split E]
  ext <;> simp [remove, sig] <;> omega

theorem removed_abs {x : ℤ} {a : ℕ}
    (h : 0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ x ∨ x ≤ (a : ℤ) ∧ (a : ℤ) ≤ 0) :
    a ≤ x.natAbs ∧ (x - a).natAbs = x.natAbs - a := by omega

/-- On the domain of nonzero marked truncation the formulas agree. -/
theorem contains_unmark (h : X.contains (intPair a)) :
    a ≤ hd X.unmark ∧ point (ILS.unmark (X.truncate (intPair a))) =
      point (remove X.unmark a) := by
  cases X with
  | nil =>
    simp [ILS.contains, intPair] at h
    rw [show a = (0,0) from Prod.ext h.1 h.2, remove_zero]
    exact ⟨le_rfl,rfl⟩
  | cons x X =>
    obtain ⟨hp,ep⟩ := removed_abs (x := x.1) (a := a.1) h.1
    obtain ⟨hq,eq⟩ := removed_abs (x := x.2) (a := a.2) h.2
    refine ⟨⟨hp,hq⟩,?_⟩
    simp only [ILS.truncate, intPair, unmark_cons, absPair, remove, hd_cons, List.tail_cons,
      ep, eq]
    rfl

noncomputable section

/-- Truncation (9.26) followed by forgetting the marks. -/
def forgetCut (X : ILS) (a : Signs) : Cycle := by
  classical
  exact if X.contains (intPair a) then basis (ILS.unmark (X.truncate (intPair a))) else 0

/-- Equation (9.29) on signed diagrams, extended by zero. -/
def signedCut (E : SYD) (a : Signs) : Cycle :=
  if a ≤ hd E then basis (remove E a) else 0

theorem forgetCut_of_contains (h : X.contains (intPair a)) :
    forgetCut X a = signedCut X.unmark a := by
  classical
  obtain ⟨ha,he⟩ := contains_unmark h
  simp only [forgetCut, signedCut, ite_eq_left h, ite_eq_left ha, basis, he]

theorem forgetCut_iff (X : ILS) (a : Signs) :
    forgetCut X a = signedCut X.unmark a ↔
      (a ≤ hd X.unmark → X.contains (intPair a)) := by
  classical
  by_cases h : X.contains (intPair a)
  · exact iff_of_true (forgetCut_of_contains h) (fun _ ↦ h)
  simp only [forgetCut, ite_eq_right h, signedCut]
  split
  · rename_i ha
    rw [iff_false_intro (show ¬(a ≤ hd X.unmark → X.contains (intPair a)) from fun hu ↦ h (hu ha)), iff_false, eq_comm]
    simp [basis]
  · simp_all

/-- No function on signed diagrams makes (9.26) commute with (9.27)
on all B markings, already for a one-box diagram. -/
theorem truncation_does_not_descend :
    ¬ ∃ f : Point → Cycle, ∀ X : ILS, X.ValidFor .Bplus →
      f (point X.unmark) = forgetCut X (1,0) := by
  rintro ⟨f,hf⟩
  let P : ILS := [(1,0)]
  let M : ILS := [(-1,0)]
  have hv (x : ℤ) : ILS.ValidFor [(x,0)] .Bplus := by
    intro i hi he
    simp only [List.length_cons, List.length_nil] at hi
    omega
  have he : P.unmark = M.unmark := rfl
  have hh : forgetCut P (1,0) = forgetCut M (1,0) :=
    (hf P (hv 1)).symm.trans ((congrArg (fun E ↦ f (point E)) he).trans (hf M (hv (-1))))
  simp [forgetCut, P, M, ILS.contains, intPair, basis] at hh

/-- The two possible first-row removals, evaluated with an arbitrary
subsequent signed-diagram operation. -/
def markedSplit (X : ILS) (f : SYD → Cycle) : Cycle :=
  (if 0 < (mark X).1 then f ((0,0) :: remove X.unmark (1,0)) else 0) +
  (if 0 < (mark X).2 then f ((0,0) :: remove X.unmark (0,1)) else 0)

def signedSplit (E : SYD) (f : SYD → Cycle) : Cycle :=
  (if 0 < (hd E).1 then f ((0,0) :: remove E (1,0)) else 0) +
  (if 0 < (hd E).2 then f ((0,0) :: remove E (0,1)) else 0)

@[simp] theorem mark_det (X : ILS) : mark (X.twistBD (-1) (-1)) = -mark X := by
  cases X <;> simp [mark, ILS.twistBD, List.mapIdx_cons, ILS.twistBDRow]
  rfl

@[simp] theorem unmark_det (X : ILS) :
    ILS.unmark (X.twistBD (-1) (-1)) = X.unmark :=
  ILS.unmark_twist _ (Or.inr rfl) (Or.inr rfl)

private theorem both_signs (x : ℤ) (z : Cycle) :
    (if 0 < x then z else 0) + (if 0 < -x then z else 0) =
    if 0 < x.natAbs then z else 0 := by
  split_ifs <;> first | omega | simp

/-- The compensation used in Proposition 10.5(b). -/
theorem split_det (X : ILS) (f : SYD → Cycle) :
    markedSplit X f + markedSplit (X.twistBD (-1) (-1)) f = signedSplit X.unmark f := by
  simp only [markedSplit, signedSplit, mark_det, unmark_det, Prod.fst_neg, Prod.snd_neg]
  rw [add_add_add_comm, both_signs, both_signs]
  have he := abs_mark X
  simp only [absPair, Prod.ext_iff] at he
  simp only [he.1, he.2]

end
end BMSZ.Orbit.SYD
