import CombUnipotent.Unitary.UFReadValue
import CombUnipotent.Unitary.UFReadRow
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The orbit of a rank-one input has the required scalar coefficient. -/
theorem hilbertRead_translated_input (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (a : I → ℂ) (v : I → ℂ) (k : K) (w : V) : hilbertRead v (R k (hilbertInput a w)) = matrixTest a (T k⁻¹) v • U k w := by
  rw [hilbertRead_action_apply T U R hR k v, hilbertRead_row a v (T k⁻¹) w, map_smul]

end BMSZ.Theory.Paper.JAMS
