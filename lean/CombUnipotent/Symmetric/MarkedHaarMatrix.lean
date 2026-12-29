import CombUnipotent.Symmetric.MarkedHaarCharacter
import CombUnipotent.Symmetric.MarkedSheetHomeo

/-! # Simple admissible actions of the matrix line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual
open Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x : Marked n}
  {W : Type} [AddCommGroup W] [Module ℂ W] {B : Basis (Fin n) ℂ W}

theorem linear_scalar {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B)
    (Y : Action (lineGroup B X.group.subtype)) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : letI := matrixTopology B
        ∀ v, Continuous fun g ↦ Y.act g v)
    (ha : IrreducibleMultiplicity (h.linearEquiv.toMonoidHom.comp (x.circleGroup false).subtype) (operators Y))
    (hs : Y.Simple) :
    letI := matrixTopology B
    finrank ℂ Y.V = 1 ∧
      ∃! χ : (lineGroup B X.group.subtype) →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  let := matrixTopology B
  letI : SecondCountableTopology (x.torus false) := countable_torus x false
  exact character_of_coordinates h.linearEquiv h.linear_homeomorph.continuous
    h.linear_homeomorph.symm.continuous
    _ (x.maximal_compact false) Y hv hc ha hs

theorem unitary_scalar {X : UnitaryData W} (h : x.UnitaryFrame X B)
    (Y : Action (lineGroup B X.group.subtype)) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : letI := matrixTopology B
        ∀ v, Continuous fun g ↦ Y.act g v)
    (ha : IrreducibleMultiplicity (h.unitaryEquiv.toMonoidHom.comp (x.circleGroup true).subtype) (operators Y))
    (hs : Y.Simple) :
    letI := matrixTopology B
    finrank ℂ Y.V = 1 ∧
      ∃! χ : (lineGroup B X.group.subtype) →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  let := matrixTopology B
  letI : SecondCountableTopology (x.torus true) := countable_torus x true
  exact character_of_coordinates h.unitaryEquiv h.unitary_homeomorph.continuous
    h.unitary_homeomorph.symm.continuous
    _ (x.maximal_compact true) Y hv hc ha hs

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
