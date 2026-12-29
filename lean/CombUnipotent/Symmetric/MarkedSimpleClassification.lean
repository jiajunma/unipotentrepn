import CombUnipotent.Symmetric.MarkedSimpleMultiplicity

/-! # Continuous scalar characters and equivalence of admissible simple actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen.Moment
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)

variable [TopologicalSpace G]

/-- A continuous scalar character has all the topological and compact
multiplicity properties in the classification. -/
theorem simple_line_of_continuous (χ : G →* ℂ) (hc : Continuous χ) :
    (lineAction χ).Simple ∧ (∀ x, Continuous fun g ↦ (lineAction χ).act g x) ∧
      IrreducibleMultiplicity i (operators (lineAction χ)) ∧
      PolynormableSpace ℂ (lineAction χ).V ∧ FirstCountableTopology (lineAction χ).V ∧
      @CompleteSpace (lineAction χ).V (IsTopologicalAddGroup.rightUniformSpace _) := by
  refine ⟨lineAction_simple χ, lineAction_strong χ hc, multiplicity_of_finite i _,
    inferInstance, inferInstance, ?_⟩
  change @CompleteSpace ℂ (IsTopologicalAddGroup.rightUniformSpace _)
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulRightInvariant] [SecondCountableTopology K]
  [IsMulCommutative G] [ContinuousInv G] (Y : Action G)
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]
  [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]

include dk in
theorem equiv_iff_same_scalar (hi : Continuous i)
    (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hw : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ x, Continuous fun g ↦ X.act g x) (hd : ∀ y, Continuous fun g ↦ Y.act g y)
    (hm : IrreducibleMultiplicity i (operators X))
    (hn : IrreducibleMultiplicity i (operators Y)) (hs : X.Simple) (ht : Y.Simple)
    (χ ψ : G →* ℂ) (hχ : ∀ g v, X.act g v = χ g • v)
    (hψ : ∀ g v, Y.act g v = ψ g • v) :
    (∃ f : X.V ≃L[ℂ] Y.V, ∀ g v, f (X.act g v) = Y.act g (f v)) ↔ χ = ψ := by
  have := finite_cartan i X dk hi hv hc hm hs
  have := finite_cartan i Y dk hi hw hd hn ht
  rw [← character_eq_iff X Y hs ht, (ofSimple X hs).character_unique χ hχ,
    (ofSimple Y ht).character_unique ψ hψ]

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
