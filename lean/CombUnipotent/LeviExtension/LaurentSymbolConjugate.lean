import CombUnipotent.LeviExtension.LaurentSectionExtension
import CombUnipotent.LeviExtension.LaurentSectionTransport
import CombUnipotent.LeviExtension.LaurentTotalOperator
import CombUnipotent.LeviExtension.LaurentOperatorMap
import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentGeometricInduction

/-! # Conjugating T interchanges with the two-term Laurent total operator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Conjugating T interchanges with the two-term Laurent total operator. -/
theorem laurent_symbol_conjugate (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M) (A B : End ℂ F)
    (h : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) = e.symm (Finsupp.single (i + 1) (A f)) + e.symm (Finsupp.single i (B f))) :
    ∀ x : Ω ⊗[ℂ] M, laurentSectionExtension Ω e (T.baseChange Ω x) =
      (laurentTotalOperator (A.baseChange Ω) (B.baseChange Ω)) (laurentSectionExtension Ω e x) := by
  intro x
  let L : (Ω ⊗[ℂ] M) →ₗ[Ω] (ℤ →₀ (Ω ⊗[ℂ] F)) :=
    (laurentSectionExtension Ω e).toLinearMap.comp (T.baseChange Ω)
  let R : (Ω ⊗[ℂ] M) →ₗ[Ω] (ℤ →₀ (Ω ⊗[ℂ] F)) :=
    (laurentTotalOperator (A.baseChange Ω) (B.baseChange Ω)).comp
      (laurentSectionExtension Ω e).toLinearMap
  have hLR : ∀ v, L v = R v := by
    refine laurent_geometric_induction (Ω := Ω)
      (Z := ℤ →₀ (Ω ⊗[ℂ] F)) (e := e) (R := L) (S := R) ?_
    intro z i f
    have hL :
        L (z ⊗ₜ[ℂ] e.symm (Finsupp.single i f)) =
          Finsupp.single (i + 1) (z ⊗ₜ[ℂ] A f) +
            Finsupp.single i (z ⊗ₜ[ℂ] B f) := by
      calc
        L (z ⊗ₜ[ℂ] e.symm (Finsupp.single i f)) =
            laurentSectionExtension Ω e
              (z ⊗ₜ[ℂ] T (e.symm (Finsupp.single i f))) := by
          simp [L, LinearMap.baseChange_tmul]
        _ = laurentSectionExtension Ω e
              (z ⊗ₜ[ℂ] (e.symm (Finsupp.single (i + 1) (A f)) +
                e.symm (Finsupp.single i (B f)))) := by
          rw [h i f]
        _ = _ := by
          rw [TensorProduct.tmul_add, map_add,
            laurent_section_transport (Ω := Ω) e z (i + 1) (A f),
            laurent_section_transport (Ω := Ω) e z i (B f)]
    have hR :
        R (z ⊗ₜ[ℂ] e.symm (Finsupp.single i f)) =
          Finsupp.single (i + 1) (z ⊗ₜ[ℂ] A f) +
            Finsupp.single i (z ⊗ₜ[ℂ] B f) := by
      calc
        R (z ⊗ₜ[ℂ] e.symm (Finsupp.single i f)) =
            (laurentTotalOperator (A.baseChange Ω) (B.baseChange Ω))
              (Finsupp.single i (z ⊗ₜ[ℂ] f)) := by
          simp [R, laurent_section_transport (Ω := Ω) e z i f]
        _ = _ := by
          simp [laurentTotalOperator, laurentOperatorMap, laurentShift,
            LinearMap.baseChange_tmul]
    exact hL.trans hR.symm
  exact hLR x

end BMSZ.Theory.LeviExtension.Effective
