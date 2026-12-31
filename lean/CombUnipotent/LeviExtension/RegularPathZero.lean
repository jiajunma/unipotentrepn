import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.LeviExtension.RegularPathSpecialize
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Vanishing on every complex point of the regular path forces the polynomial to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
variable {Ω ι : Type} [Field Ω] [Algebra ℂ Ω] (u v : ι → ℂ)

/-- Vanishing on every complex point of the regular path forces the polynomial to vanish. -/
theorem regular_path_zero (F : MvPolynomial ι ℂ) (hF : ∀ a : ℂ, MvPolynomial.aeval (fun i ↦ u i + a * v i) F = 0) : MvPolynomial.aeval (fun i ↦ MvPolynomial.C (u i) + MvPolynomial.X () * MvPolynomial.C (v i)) F = (0 : MvPolynomial Unit ℂ) := by
  let p : MvPolynomial Unit ℂ :=
    MvPolynomial.aeval
      (fun i ↦ MvPolynomial.C (u i) + MvPolynomial.X () * MvPolynomial.C (v i)) F
  change p = (0 : MvPolynomial Unit ℂ)
  apply MvPolynomial.funext
  intro x
  have hx : x = fun _ : Unit ↦ x () := by
    funext i
    cases i
    rfl
  calc
    MvPolynomial.eval x p = MvPolynomial.aeval x p := by
      rw [MvPolynomial.aeval_eq_eval]
    _ = MvPolynomial.aeval (fun _ : Unit ↦ x ()) p := by
      exact congrArg (fun f : Unit → ℂ ↦ MvPolynomial.aeval f p) hx
    _ = MvPolynomial.aeval
          (fun i ↦ algebraMap ℂ ℂ (u i) + x () * algebraMap ℂ ℂ (v i)) F := by
      exact regular_path_specialize (Ω := ℂ) (u := u) (v := v) (F := F) (c := x ())
    _ = MvPolynomial.aeval (fun i ↦ u i + x () * v i) F := by
      apply congrArg (fun f : ι → ℂ ↦ MvPolynomial.aeval f F)
      funext i
      rfl
    _ = 0 := hF (x ())
    _ = MvPolynomial.eval x (0 : MvPolynomial Unit ℂ) := by
      simp

end BMSZ.Theory.LeviExtension.CompactBase
