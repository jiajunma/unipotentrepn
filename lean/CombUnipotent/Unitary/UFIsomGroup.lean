import CombUnipotent.Unitary.UFIsomLift
import CombUnipotent.Unitary.UFIsomId
import CombUnipotent.Unitary.UFIsomComp
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The simultaneous projection uses a genuine unitary action on the Hilbert sum. -/
theorem hilbertColumnAction_representation (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T)  : ∃ L : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => V)), ∀ k x, L k x = hilbertColumnAction T U k x := by
  classical
  have hex : ∀ k : K, ∃ L : PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => V), ∀ x, L x = hilbertColumnAction T U k x :=
    fun k => hilbertColumnAction_equiv T U h k
  choose L hL using hex
  refine ⟨{ toFun := L, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro x
    change L 1 x = x
    rw [hL 1 x]
    exact hilbertColumnAction_one T U h x
  · intro g k
    apply LinearIsometryEquiv.ext
    intro x
    change L (g * k) x = L g (L k x)
    calc
      L (g * k) x = hilbertColumnAction T U (g * k) x := hL (g * k) x
      _ = hilbertColumnAction T U g (hilbertColumnAction T U k x) :=
        hilbertColumnAction_mul T U h g k x
      _ = L g (L k x) := by
        rw [← hL k x, ← hL g]
  · intro k x
    exact hL k x

end BMSZ.Theory.Paper.JAMS
