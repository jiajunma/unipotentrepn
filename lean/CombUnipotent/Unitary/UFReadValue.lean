import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation carries the column translate to the given group action. -/
theorem hilbertRead_action_apply (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (k : K) (v : I → ℂ) (x : PiLp 2 (fun _ : I => V)) :
  hilbertRead v (R k x) = U k (hilbertRead (T k⁻¹ *ᵥ v) x) := by
  rw [hR k x]
  exact hilbertColumnAction_evaluate T U k v x

end BMSZ.Theory.Paper.JAMS
