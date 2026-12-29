import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Analysis.QuotientDualMultiplicity
import CombUnipotent.Analysis.IntegralGradedAverages

/-! # Compact multiplicities and finite rank for Hausdorff actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen.Moment
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)

theorem multiplicity_of_finite [FiniteDimensional ℂ X.V] :
    IrreducibleMultiplicity i (operators X) := by
  intro S hS _ _ _ _
  infer_instance

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulRightInvariant] [SecondCountableTopology K]
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]

/-- Obtain the compact rank condition without choosing a contragredient. -/
theorem rank_of_multiplicity
    (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)
    (hm : IrreducibleMultiplicity i (operators X)) :
    Admissible dk i (operators X) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := separating (X := X.V)
  have ht (x) : Continuous fun k ↦ operators X (i k)⁻¹ x := hc x
  exact finite_rank_of_separation i (operators X)
    (fun h ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr h)
    ((finiteMultiplicity_iff i (operators X) dk).mpr hm) ht
    (accepts_compact (i := fun k ↦ (i k)⁻¹) ht)

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
