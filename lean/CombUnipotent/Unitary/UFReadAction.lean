import CombUnipotent.Unitary.UFJointRealAction
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The original column action is a real isometric representation. -/
theorem hilbertRead_action (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T)  : ∃ R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V)), ∀ k x, R k x = hilbertColumnAction T U k x := by
  obtain ⟨L, hL⟩ := hilbertColumnAction_representation T U h
  obtain ⟨R, hR⟩ := paired_orbit_real_action L
  exact ⟨R, fun k x => (hR k x).trans (hL k x)⟩

end BMSZ.Theory.Paper.JAMS
