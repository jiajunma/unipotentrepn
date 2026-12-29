import CombUnipotent.Symmetric.MarkedCentralAverage

/-! # From irreducible compact multiplicities to one-dimensional actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen.Moment
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)
variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulRightInvariant] [SecondCountableTopology K]
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]

include dk in
theorem finite_of_multiplicity (hz : ∀ g k, Commute g (i k))
    (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)
    (hm : IrreducibleMultiplicity i (operators X)) (hs : X.Simple) :
    FiniteDimensional ℂ X.V :=
  finite_of_admissible i X dk hz hc (rank_of_multiplicity i X dk hv hc hm) hs

variable [IsMulCommutative G] [TopologicalSpace G] [ContinuousInv G]
  (hi : Continuous i) (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
  (hc : ∀ x, Continuous fun g ↦ X.act g x)
  (hm : IrreducibleMultiplicity i (operators X)) (hs : X.Simple)

include dk hi hv hc hm hs

theorem finite_cartan : FiniteDimensional ℂ X.V :=
  finite_of_multiplicity i X dk (fun g k ↦ mul_comm' g (i k)) hv
    (fun x ↦ (hc x).comp hi.inv) hm hs

theorem dimension_of_multiplicity : Module.finrank ℂ X.V = 1 := by
  have := finite_cartan i X dk hi hv hc hm hs
  exact (ofSimple X hs).dimension

/-- The scalar identity is on the original representation space. -/
theorem continuous_character :
    ∃! χ : G →* ℂ, Continuous χ ∧ ∀ g v, X.act g v = χ g • v := by
  have := finite_cartan i X dk hi hv hc hm hs
  let P := ofSimple X hs
  exact ⟨P.character, ⟨character_continuous X hs hc, P.character_apply⟩,
    fun χ hχ ↦ (P.character_unique χ hχ.2).symm⟩

theorem equiv_character_line :
    ∃ χ : G →* ℂ, Continuous χ ∧
      ∃ f : X.V ≃L[ℂ] ℂ, ∀ g v, f (X.act g v) = χ g * f v := by
  have := finite_cartan i X dk hi hv hc hm hs
  let χ := (ofSimple X hs).character
  refine ⟨χ, character_continuous X hs hc, ?_⟩
  exact (character_eq_iff X (lineAction χ) hs (lineAction_simple χ)).mp (character_line χ).symm

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
