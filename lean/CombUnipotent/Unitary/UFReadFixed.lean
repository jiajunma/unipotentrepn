import CombUnipotent.Unitary.UFReadValue
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A fixed column gives the full intertwining equation. -/
theorem hilbertRead_fixed (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (x : PiLp 2 (fun _ : I => V)) (hx : ∀ k, R k x = x) (k : K) (v : I → ℂ) : hilbertRead v x = U k (hilbertRead (T k⁻¹ *ᵥ v) x) := by
  simpa only [hx k] using (hilbertRead_action_apply T U R hR k v x)

end BMSZ.Theory.Paper.JAMS
