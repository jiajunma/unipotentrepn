import CombUnipotent.LeviExtension.FormalPointProjection
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Vanishing of the induced tensor forces each coordinate polynomial to vanish -/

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

/-- Vanishing of the induced tensor forces each coordinate polynomial to vanish. -/
theorem formal_point_equation (hW : linear_model b w p W) (hq : ∀ l : Dual ℂ X, q (matrixChartPolynomial b l) = read l t) (h : p.lTensor S t = 0) : ∀ i, q (W i) = 0 := by
  intro i
  let L : Dual ℂ Y := (LinearMap.proj i).comp w.toLinearMap
  let l : Dual ℂ X := L.comp p
  have hread : read l t = 0 := by
    calc
      read l t = read (L.comp p) t := by rfl
      _ = read L (p.lTensor S t) := (read_map p L t).symm
      _ = read L 0 := by rw [h]
      _ = 0 := map_zero (read L)
  have hpoly : matrixChartPolynomial b l = W i := by
    apply polynomial_ext b
    intro x
    calc
      MvPolynomial.aeval (b x) (matrixChartPolynomial b l) = l x :=
        matrix_chart_entry_eval b l x
      _ = w (p x) i := by simp [l, L]
      _ = MvPolynomial.aeval (b x) (W i) := (hW i x).symm
  calc
    q (W i) = q (matrixChartPolynomial b l) :=
      congrArg (fun r => q r) hpoly.symm
    _ = read l t := hq l
    _ = 0 := hread

end BMSZ.Theory.LeviExtension.Effective
