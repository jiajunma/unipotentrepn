import CombUnipotent.Unitary.UFIsomUnitary
import CombUnipotent.Unitary.UFIsomApply
import CombUnipotent.Unitary.UFIsomTotal
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The actual Hilbert column action preserves the complex inner product. -/
theorem hilbertColumnAction_inner (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (k : K) (x y : PiLp 2 (fun _ : I => V)) : ⟪hilbertColumnAction T U k x, hilbertColumnAction T U k y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, hilbertColumnAction_apply,
    LinearIsometryEquiv.inner_map_map]
  exact mixColumns_inner_sum (T k⁻¹) (unitaryMatrixAction_inv_mul_adjoint T h k)
    (fun j => x j) (fun j => y j)

end BMSZ.Theory.Paper.JAMS
