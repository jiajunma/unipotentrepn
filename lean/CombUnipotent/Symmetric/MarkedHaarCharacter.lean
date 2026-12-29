import CombUnipotent.Symmetric.MarkedHaarInclusion
import CombUnipotent.Symmetric.MarkedSimpleMultiplicity

/-! # The scalar theorem using the maximal compact in coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual
open MeasureTheory TopologicalSpace

variable {H G : Type} [CommGroup H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
  (e : H ≃* G) (hf : Continuous e) (hi : Continuous e.symm)
  (L : Subgroup H) (hm : IsGreatest {U : Subgroup H | IsCompact (U : Set H)} L)
  (Y : Action G) [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
  (hv : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
  (hc : ∀ v, Continuous fun g ↦ Y.act g v)
  (ha : IrreducibleMultiplicity (e.toMonoidHom.comp L.subtype) (operators Y))
  (hs : Y.Simple)

include hf hi hm hv hc ha hs in
/-- The hypotheses on the representation refer to the original topology
and the compact map from coordinates. The measure is constructed here. -/
theorem character_of_coordinates :
    finrank ℂ Y.V = 1 ∧
      ∃! χ : G →* ℂ, Continuous χ ∧ ∀ g v, Y.act g v = χ g • v := by
  obtain ⟨hcomm, htop, _, hL, _⟩ := compact_inclusion e hf hi L hm
  obtain ⟨hK, hT, hS, hG⟩ := compact_source L hm.1
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  obtain ⟨dk, hd, ho, hr⟩ := compact_haar L
  exact ⟨dimension_of_multiplicity _ Y dk hL hv hc ha hs,
    continuous_character _ Y dk hL hv hc ha hs⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
