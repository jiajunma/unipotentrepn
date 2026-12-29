import CombUnipotent.Symmetric.MarkedHaarMatrix

/-! # The scalar conclusion on the ordinary and genuine unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual
open Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x : Marked n}
  {g : GroupLabel} {s : BMSZ.Orbit.Signs}

theorem plain_scalar {C : Basis (Fin n) ℂ (Axis g → ℂ)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false)
    (Y : Action (Sheet.Lines C)) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ v, Continuous fun g ↦ Y.act g v)
    (ha : IrreducibleMultiplicity ((h.plainEquiv hg).toMonoidHom.comp (x.circleGroup true).subtype) (operators Y))
    (hs : Y.Simple) :
    finrank ℂ Y.V = 1 ∧
      ∃! χ : (Sheet.Lines C) →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  letI : SecondCountableTopology (x.torus true) := countable_torus x true
  exact character_of_coordinates (h.plainEquiv hg) (h.plain_continuous hg)
    (h.plain_symm_continuous hg)
    _ (x.maximal_compact true) Y hv hc ha hs

theorem cover_scalar {C : Basis (Fin n) ℂ (Axis (true, s) → ℂ)}
    (h : x.UnitaryFrame (signatureSpace (true, s)) C)
    (Y : Action (Sheet.Lines C)) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ v, Continuous fun g ↦ Y.act g v)
    (ha : IrreducibleMultiplicity (h.coverEquiv.toMonoidHom.comp x.circleCover.subtype) (operators Y))
    (hs : Y.Simple) :
    finrank ℂ Y.V = 1 ∧
      ∃! χ : (Sheet.Lines C) →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  letI : SecondCountableTopology x.detCover := countable_cover x
  exact character_of_coordinates h.coverEquiv h.cover_continuous h.read_continuous
    _ (x.maximal_compact_cover) Y hv hc ha hs

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
