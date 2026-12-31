import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Coordinate reading after evaluation yields the character entry formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U)

/-- Coordinate reading after evaluation yields the character entry formula. -/
theorem matrix_parameter_entry (z : B →ₐ[ℂ] ℂ) (y : E) (hw : z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y) : ∀ l : Dual ℂ U, z (read l D) = l (F y) := by
  intro l
  calc
    z (read l D) = read l (z.toLinearMap.rTensor U D) :=
      (corrected_path_entry z D l (read l D) rfl).symm
    _ = read l ((1 : ℂ) ⊗ₜ[ℂ] F y) := by rw [hw]
    _ = l (F y) • (1 : ℂ) := read_pure l 1 (F y)
    _ = l (F y) := by rw [smul_eq_mul, mul_one]

end BMSZ.Theory.LeviExtension.Effective
