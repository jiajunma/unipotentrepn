import CombUnipotent.LeviExtension.FormalPointPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # The polynomial entry and tensor read agree -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)
variable {Y α : Type} [AddCommGroup Y] [Module ℂ Y]
    (w : Y ≃ₗ[ℂ] (α → ℂ)) (p : X →ₗ[ℂ] Y)
    (W : α → MvPolynomial ι ℂ) (q : MvPolynomial ι ℂ →ₐ[ℂ] S)

/-- The polynomial entry and tensor read agree. -/
theorem formal_point_projection (hW : linear_model b w p W)
    (hq : ∀ l : Dual ℂ X, q (matrixChartPolynomial b l) = read l t) (i : α) :
    q (W i) = read ((LinearMap.proj i).comp w.toLinearMap) (p.lTensor S t) := by
  unfold linear_model at hW
  let L : Dual ℂ Y := (LinearMap.proj i).comp w.toLinearMap
  change q (W i) = read L (p.lTensor S t)
  have hWi : W i = matrixChartPolynomial b (L.comp p) := by
    apply polynomial_ext b
    intro x
    calc
      MvPolynomial.aeval (b x) (W i) = w (p x) i := hW i x
      _ = (L.comp p) x := by simp [L]
      _ = MvPolynomial.aeval (b x) (matrixChartPolynomial b (L.comp p)) :=
        (matrix_chart_entry_eval b (L.comp p) x).symm
  calc
    q (W i) = q (matrixChartPolynomial b (L.comp p)) := by rw [hWi]
    _ = read (L.comp p) t := hq (L.comp p)
    _ = read L (p.lTensor S t) := (read_map p L t).symm

end BMSZ.Theory.LeviExtension.Effective
