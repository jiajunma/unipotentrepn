import CombUnipotent.Unitary.UFIsomApply
import CombUnipotent.Unitary.UFIsomProd
import CombUnipotent.Unitary.UFIsomMap
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Hilbert column action respects the original group multiplication. -/
theorem hilbertColumnAction_mul (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (g k : K) (x : PiLp 2 (fun _ : I => V)) : hilbertColumnAction T U (g * k) x = hilbertColumnAction T U g (hilbertColumnAction T U k x) := by
  apply PiLp.ext
  intro i
  simp only [hilbertColumnAction_apply]
  have hleft :
      mixColumns (T (g * k)⁻¹) (fun j => x j) i =
        mixColumns (T g⁻¹) (mixColumns (T k⁻¹) (fun j => x j)) i := by
    rw [_root_.mul_inv_rev g k, h.2.1 k⁻¹ g⁻¹]
    exact mixColumns_mul (T k⁻¹) (T g⁻¹) (fun j => x j) i
  have hright :
      mixColumns (T g⁻¹)
          (fun j => U k (mixColumns (T k⁻¹) (fun j => x j) j)) i =
        U k (mixColumns (T g⁻¹) (mixColumns (T k⁻¹) (fun j => x j)) i) := by
    exact mixColumns_map (U k) (T g⁻¹)
      (mixColumns (T k⁻¹) (fun j => x j)) i
  rw [hleft, hright]
  simp [map_mul]

end BMSZ.Theory.Paper.JAMS
