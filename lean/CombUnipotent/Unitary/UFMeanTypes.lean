import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFMeanEval
import CombUnipotent.Unitary.UFMeanReal
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- All normalized evaluations lie in a common finite real space. -/
theorem compact_type_fixed_image (r : K →* Module.End ℂ V) (hr : FiniteTypes r) (τ : K →* Module.End ℂ Z) (v : Z) (B : W → V) (c : ℝ) (hc : 0 < c) (hF : ∀ z : W, ∃ A : Z →ₗ[ℂ] V, (∀ k u, A (τ k u) = r k (A u)) ∧ c • B z = A v) : ∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧ ∀ z, B z ∈ E := by
  obtain ⟨S, hS, hEval⟩ := compact_type_evaluation r hr τ v
  refine ⟨S.restrictScalars ℝ, compact_type_real S hS, ?_⟩
  intro z
  obtain ⟨A, hA, hAv⟩ := hF z
  have hmem : c • B z ∈ S.restrictScalars ℝ := by
    change c • B z ∈ S
    rw [hAv]
    exact hEval A hA
  have hmem' := (S.restrictScalars ℝ).smul_mem c⁻¹ hmem
  rwa [inv_smul_smul₀ hc.ne'] at hmem'

end BMSZ.Theory.Paper.JAMS
