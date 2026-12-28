import CombUnipotent.Theory.GoodIntegralVectorGraph

/-! # Uniform structure and countability for continuous vector functions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]

open scoped Uniformity UniformConvergence

omit [Group H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [PolynormableSpace ℂ E] [CompleteSpace E] [Module ℂ E]
  [FirstCountableTopology E] [T2Space E] in
theorem continuousMap_uniform : IsUniformAddGroup C(H,E) := by
  let j : C(H,E) →+ H →ᵤ[{K | IsCompact K}] E := {
    toFun := ContinuousMap.toUniformOnFunIsCompact
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }
  have h := IsUniformAddGroup.comap j
  have e : UniformSpace.comap j inferInstance = (inferInstance : UniformSpace C(H,E)) :=
    UniformSpace.ext rfl
  rw [e] at h
  exact h

omit [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E] [T2Space H] [Module ℂ E] in
theorem continuousMap_countable : FirstCountableTopology C(H,E) := by
  have : IsCountablyGenerated (𝓤 E) := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  exact UniformSpace.firstCountableTopology C(H,E)

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
