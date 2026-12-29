import CombUnipotent.Symmetric.MarkedHaarCharacter

/-! # Simple admissible actions of ordinary tori and their covers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual

variable {n : ℕ} {x : Marked n}

theorem torus_scalar {u : Bool}
    (Y : Action (x.torus u)) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ v, Continuous fun g ↦ Y.act g v)
    (ha : IrreducibleMultiplicity (x.circleGroup u).subtype (operators Y))
    (hs : Y.Simple) :
    finrank ℂ Y.V = 1 ∧
      ∃! χ : (x.torus u) →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  letI : SecondCountableTopology (x.torus u) := countable_torus x u
  exact character_of_coordinates (MulEquiv.refl (x.torus u)) continuous_id continuous_id
    _ (x.maximal_compact u) Y hv hc ha hs

theorem lift_scalar (x : Marked n)
    (Y : Action (x.detCover)) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ v, Continuous fun g ↦ Y.act g v)
    (ha : IrreducibleMultiplicity x.circleCover.subtype (operators Y))
    (hs : Y.Simple) :
    finrank ℂ Y.V = 1 ∧
      ∃! χ : (x.detCover) →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  letI : SecondCountableTopology x.detCover := countable_cover x
  exact character_of_coordinates (MulEquiv.refl x.detCover) continuous_id continuous_id
    _ (x.maximal_compact_cover) Y hv hc ha hs

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
