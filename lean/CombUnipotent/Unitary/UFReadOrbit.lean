import CombUnipotent.Unitary.UFReadFixed
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every group translate of the output is evaluated in the same column. -/
theorem hilbertRead_fixed_orbit (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (x : PiLp 2 (fun _ : I => V)) (hx : ∀ k, R k x = x) (k : K) (v : I → ℂ)  : U k (hilbertRead v x) = hilbertRead (T k *ᵥ v) x := by
  have h := hilbertRead_fixed T U R hR x hx k⁻¹ v
  simp only [inv_inv] at h
  calc
    U k (hilbertRead v x) =
        U k (U k⁻¹ (hilbertRead (T k *ᵥ v) x)) := by rw [h]
    _ = (U k * U k⁻¹) (hilbertRead (T k *ᵥ v) x) := rfl
    _ = U (k * k⁻¹) (hilbertRead (T k *ᵥ v) x) := by
      rw [map_mul]
    _ = hilbertRead (T k *ᵥ v) x := by simp

end BMSZ.Theory.Paper.JAMS
