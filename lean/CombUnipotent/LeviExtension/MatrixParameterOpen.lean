import CombUnipotent.LeviExtension.MatrixParameterEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # The source matrix-parameter equation implies the coordinatewise entry equations on the same near-zero locus -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U)

/-- The source matrix-parameter equation implies the coordinatewise entry equations on the same near-zero locus. -/
theorem matrix_parameter_open (t : σ) :
    near_zero e (fun y ↦ e y t ≠ 0 → ∃ z : B →ₐ[ℂ] ℂ, z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y) →
      near_zero e (fun y ↦ e y t ≠ 0 → ∃ z : B →ₐ[ℂ] ℂ, ∀ i, z (read (v.coord i) D) = v.coord i (F y)) := by
  intro h
  refine near_zero.mono h ?_
  intro y hy hty
  obtain ⟨w, hw⟩ := hy hty
  refine ⟨w, fun i ↦ ?_⟩
  have h1 := corrected_path_entry w D (v.coord i) (read (v.coord i) D) rfl
  have h2 := congrArg (fun T : ℂ ⊗[ℂ] U ↦ read (v.coord i) T) hw
  calc
    w (read (v.coord i) D) =
        read (v.coord i) (w.toLinearMap.rTensor U D) := h1.symm
    _ = read (v.coord i) ((1 : ℂ) ⊗ₜ[ℂ] F y) := h2
    _ = (v.coord i (F y)) • (1 : ℂ) := read_pure (v.coord i) (1 : ℂ) (F y)
    _ = v.coord i (F y) := by rw [smul_eq_mul, mul_one]

end BMSZ.Theory.LeviExtension.Effective
