import CombUnipotent.Symmetric.MarkedExchangeUnitary
import CombUnipotent.Symmetric.MarkedSheetParameter

/-!
# Compact imaginary roots in the matrix models

The relation is tested on an imaginary pair. Both root spaces must occur
in the complexified tangent space of the same compact subgroup. On a sheet
the calculation also retains the central phase equation.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {x : Marked n}
  {B : Basis (Fin n) ℂ W} {i j : Fin n}

theorem linear_commonCompact_iff {q : Bool} {X : LinearData q W}
    (h : x.LinearFrame X B) (him : x.imaginary false i j) :
    letI := Frame.matrixTopology B
    commonCompact X.group.subtype 1 B (root B i j) ↔ q = true := by
  obtain ⟨hij, hp⟩ := (x.linear_iff i j).mp him
  cases q
  · exact iff_of_false (real_noncompact h hij hp) Bool.false_ne_true
  · exact iff_of_true (quaternionic_compact h hij hp) rfl

theorem unitary_commonCompact_iff [FiniteDimensional ℂ W] {X : UnitaryData W}
    (h : x.UnitaryFrame X B) (him : x.imaginary true i j) :
    letI := Frame.matrixTopology B
    commonCompact X.group.subtype 1 B (root B i j) ↔ h.signed.matchingSigns i j := by
  let := Frame.matrixTopology B
  obtain ⟨hij, hi, hj⟩ := (x.unitary_iff i j).mp him
  rw [matchingSigns, equal_signs_iff B h]
  refine ⟨fun hc ↦ ?_, unitary_compact h hij hi hj⟩
  exact Classical.byContradiction fun hs ↦ unitary_noncompact h hij hi hj hs hc

open Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

theorem sheet_commonCompact_iff {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) C) (him : x.imaginary true i j) :
    commonCompact (Sheet.linear g) (scalar g) C (root C i j) ↔
      h.signed.matchingSigns i j := by
  obtain ⟨hij, hi, hj⟩ := (x.unitary_iff i j).mp him
  rw [matchingSigns, equal_signs_iff C h]
  refine ⟨fun hc ↦ ?_, sheet_compact h hij hi hj⟩
  exact Classical.byContradiction fun hs ↦ sheet_noncompact h hij hi hj hs hc

theorem parameter_commonCompact_iff {g : GroupLabel} {w : Fin n → ℤ}
    (P : SheetParameter g w) (him : P.x.imaginary true i j) :
    commonCompact (Sheet.linear g) (scalar g) P.B (root P.B i j) ↔
      P.x.matchingSigns i j := by
  rw [sheet_commonCompact_iff P.frame him, P.marks]

end BMSZ.Counting.Symmetric.Marked.Cartan
