import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Right translation preserves Haar measure for a trivial character. -/
theorem polar_map_mul_right [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] (h : ∀ x : G, modularCharacter x = 1) (x : G) : μ.map (fun y : G => y * x) = μ := by
  rw [isMulLeftInvariant_eq_smul (μ.map (· * x)) μ,
    ← modularCharacterFun_eq_haarScalarFactor μ]
  change modularCharacter x • μ = μ
  rw [h x, one_smul]

end BMSZ.Theory.LeviExtension
