import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Evaluation of every compact intertwiner belongs to one finite complex space. -/
theorem compact_type_evaluation (r : K →* Module.End ℂ V) (hr : FiniteTypes r) (τ : K →* Module.End ℂ Z) (v : Z) : ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ ∀ A : Z →ₗ[ℂ] V, (∀ k u, A (τ k u) = r k (A u)) → A v ∈ S := by
  obtain ⟨S, hS, hmem⟩ := hr τ
  exact ⟨S, hS, fun A hA => hmem A hA v⟩

end BMSZ.Theory.Paper.JAMS
