import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Equal basis coordinates determine the tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U)

/-- Equal basis coordinates determine the tensor. -/
theorem matrix_parameter_separation (T T' : B ⊗[ℂ] U)
    (h : ∀ (i : ι), read (v.coord i) T = read (v.coord i) T') :
    T = T' := by
  calc
    T = ∑ i, read (v.coord i) T ⊗ₜ[ℂ] v i := expand v T
    _ = ∑ i, read (v.coord i) T' ⊗ₜ[ℂ] v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i]
    _ = T' := (expand v T').symm

end BMSZ.Theory.LeviExtension.Effective
