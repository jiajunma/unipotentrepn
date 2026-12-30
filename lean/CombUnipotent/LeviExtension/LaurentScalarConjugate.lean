import CombUnipotent.LeviExtension.LaurentSectionTransport
import CombUnipotent.LeviExtension.LaurentSectionExtension
import CombUnipotent.LeviExtension.LaurentOperatorMap
import CombUnipotent.LeviExtension.LaurentGeometricInduction

/-! # Base-changed scalar conjugation holds after Laurent transport -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Base-changed scalar conjugation holds after Laurent transport. -/
theorem laurent_scalar_conjugate (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M) (A : End ℂ F)
    (h : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) = e.symm (Finsupp.single i (A f))) :
    ∀ (x : Ω ⊗[ℂ] M),
      laurentSectionExtension Ω e (T.baseChange Ω x) =
        laurentOperatorMap (A.baseChange Ω) (laurentSectionExtension Ω e x) := by
  let R : (Ω ⊗[ℂ] M) →ₗ[Ω] (ℤ →₀ (Ω ⊗[ℂ] F)) :=
    (laurentSectionExtension Ω e).toLinearMap.comp (T.baseChange Ω)
  let S : (Ω ⊗[ℂ] M) →ₗ[Ω] (ℤ →₀ (Ω ⊗[ℂ] F)) :=
    (laurentOperatorMap (A.baseChange Ω)).comp
      (laurentSectionExtension Ω e).toLinearMap
  have H : ∀ v : Ω ⊗[ℂ] M, R v = S v := by
    refine laurent_geometric_induction (Ω := Ω) (Z := ℤ →₀ (Ω ⊗[ℂ] F)) (e := e) (R := R) (S := S) ?_
    intro z i x
    change laurentSectionExtension Ω e
        (T.baseChange Ω (z ⊗ₜ[ℂ] e.symm (Finsupp.single i x))) =
      laurentOperatorMap (A.baseChange Ω)
        (laurentSectionExtension Ω e (z ⊗ₜ[ℂ] e.symm (Finsupp.single i x)))
    simp [laurentOperatorMap, LinearMap.baseChange_tmul, h,
      laurent_section_transport]
  intro x
  exact H x

end BMSZ.Theory.LeviExtension.Effective
