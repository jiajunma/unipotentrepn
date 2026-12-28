import CombUnipotent.Theory.WavefrontColumnTestAverage

/-! # Two-sided compact averages preserve the ordinary test space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open GoodIntegral.Directional GoodIntegral.Directional.Schwartz
open Filter Topology MeasureTheory BoundedContinuousFunction
open scoped Classical ContDiff

variable {G V A : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {f : G → ℂ}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)

variable [MeasurableSpace G] [OpensMeasurableSpace G]
  {K : Subgroup G} [CompactSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk]

include hu c hc in
theorem blend_member (hf : f ∈ testFunctions G) {κ : K × K → ℂ} (hκ : Continuous κ) :
    blend dk f κ ∈ testFunctions G := by
  constructor
  · obtain ⟨S,hS,he⟩ := common_support (K := K) hf.1
    refine HasCompactSupport.intro hS fun x hx ↦ ?_
    simp [blend,he x hx]
  exact Jets.average hu c hc (dk.prod dk) hf.2 hκ
    (continuous_subtypeVal.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd).inv

include hu c hc in
theorem ClassicalTests.convention (D : ClassicalTests G) :
    TestConvention dk D.space :=
  ⟨fun f ↦ Jets.inverse hu c hc f.prop.2,fun f _ hκ _ ↦ blend_member hu c hc dk f.prop hκ⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
