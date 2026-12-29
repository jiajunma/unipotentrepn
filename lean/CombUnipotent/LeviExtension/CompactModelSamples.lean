import CombUnipotent.LeviExtension.CompactModelRapid
import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzSource
import CombUnipotent.Theory.GoodIntegralSchwartzLift

/-! # Realization of the scalar inputs through the given chart map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Induction.Packing
open WavefrontRow.Incidence.Germs.Column GoodIntegral.Directional MeasureTheory
open scoped Classical

variable {H S D L F T J V : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [Group S] [MeasurableSpace S]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {u : V → H}
    [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {B : H →* (D →L[ℝ] D)} {η : S →* H} {ds : Measure S} {θ : S → ℂ}
    {q : J → T → H} {v : F → H → ℂ}

omit [IsUniformAddGroup L] [IsUniformAddGroup F] in
/-- Every compact test on the full group can be used in the
original small parabolic average. No descent to a matrix quotient
is imposed on the test. -/
theorem chart_scalar_samples (R : Source L B η ds θ q v)
    (a : Schwartz.Full (size B) R.sample)
    (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u) (hp : IsProperMap (graph B))
    (b : testFunctions H) :
    ∃ f : F, ∀ y, v f y = ∫ s, θ s * b.val (y⁻¹ * η s) ∂ds := by
  obtain ⟨x,hx⟩ := a.realizes _ (chart_test_rapid hu c hp b.prop)
  refine ⟨R.map x,fun y ↦ ?_⟩
  simp only [R.formula,hx]

end BMSZ.Theory.LeviExtension
