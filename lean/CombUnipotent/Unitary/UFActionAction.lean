import CombUnipotent.Unitary.UFActionUnit
import CombUnipotent.Unitary.UFActionProduct
import CombUnipotent.Unitary.UFActionAdjoint
import CombUnipotent.Unitary.UFActionEntry
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The basis gives a continuous unitary matrix action. -/
theorem orbit_unitary_matrix [Fintype I] [DecidableEq I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (hc : ∀ i, Continuous (fun k : K => D k (b i))) : unitaryMatrixAction (fun k : K => (LinearMap.toMatrix b.toBasis b.toBasis (D k).toLinearEquiv.toLinearMap)) := by
  refine ⟨orbit_matrix_one D b, orbit_matrix_mul D b,
    orbit_matrix_adjoint D b, ?_⟩
  intro i j
  have hinner : Continuous (fun k : K => inner ℂ (b i) (D k (b j))) :=
    Continuous.inner (𝕜 := ℂ)
      (continuous_const : Continuous fun _ : K => b i) (hc j)
  simpa only [orbit_matrix_entry] using hinner

end BMSZ.Theory.Paper.JAMS
