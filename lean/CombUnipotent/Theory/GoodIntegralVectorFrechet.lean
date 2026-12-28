import CombUnipotent.Theory.GoodIntegralVectorProduct

/-! # The Fréchet structure of the vector graph -/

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
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}

def seminorms (A : Exhaustion H) :
    SeminormFamily ℂ (graph E D S θ) (List ↥D × ℕ × Projective.Index E) :=
  fun i ↦ (compactNorm i.2.2 (A.sample i.2.1)).comp
    ((LinearMap.proj i.1).comp (graph E D S θ).subtype)

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [CompleteSpace E] [FirstCountableTopology E] [T2Space E] in
theorem topology (A : Exhaustion H) :
    WithSeminorms (seminorms (E := E) (D := D) (θ := θ) A) :=
  submodule_pi (compactNorm_topology A.sample A.continuous A.cover) _

omit [T2Space H] [CompleteSpace E] [FirstCountableTopology E] [T2Space E] in
theorem convex : PolynormableSpace ℂ (graph E D S θ) := by
  obtain ⟨A⟩ := exhaustion (H := H)
  exact (topology A).toPolynormableSpace

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [CompleteSpace E] [FirstCountableTopology E] [T2Space E] in
theorem uniform : IsUniformAddGroup (graph E D S θ) := by
  have : IsUniformAddGroup C(H,E) := continuousMap_uniform
  exact IsUniformAddGroup.comap (graph E D S θ).toAddSubgroup.subtype

omit [T2Space H] [CompleteSpace E] [T2Space E] in
theorem countable (hd : D.Finite) : FirstCountableTopology (graph E D S θ) := by
  let := hd.fintype
  have : FirstCountableTopology C(H,E) := continuousMap_countable
  exact TopologicalSpace.firstCountableTopology_induced _ (List ↥D → C(H,E)) Subtype.val

omit [T2Space H] [SecondCountableTopology H] [FirstCountableTopology E] in
theorem complete (hd : ∀ d ∈ D, Direction d) : CompleteSpace (graph E D S θ) :=
  (closed hd).isComplete.completeSpace_coe

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
