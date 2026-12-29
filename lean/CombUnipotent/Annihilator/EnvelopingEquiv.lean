import CombUnipotent.Annihilator.Adjoint

/-! # Extending a Lie automorphism to the enveloping algebra

Extend both directions and test their compositions on the generators.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.LieData

open Module UniversalEnvelopingAlgebra

variable (D : LieData)

attribute [local instance 100] LieRing.ofAssociativeRing

theorem enveloping_equiv (w : D.L ≃ₗ⁅ℂ⁆ D.L) :
    ∃ t : D.U ≃ₐ[ℂ] D.U, ∀ x, t (D.gen x) = D.gen (w x) := by
  -- Extend each Lie automorphism along the canonical inclusion.
  let F (v : D.L ≃ₗ⁅ℂ⁆ D.L) : D.U →ₐ[ℂ] D.U :=
    UniversalEnvelopingAlgebra.lift ℂ ((ι ℂ : D.L →ₗ⁅ℂ⁆ D.U).comp (v : D.L →ₗ⁅ℂ⁆ D.L))
  have hF (v : D.L ≃ₗ⁅ℂ⁆ D.L) (x : D.L) :
      F v (ι ℂ x) = ι ℂ (v x) := by
    unfold F
    rw [lift_ι_apply]
    rfl
  -- The two composites are determined by their values on generators.
  have hinv (v : D.L ≃ₗ⁅ℂ⁆ D.L) :
      (F v).comp (F v.symm) = AlgHom.id ℂ D.U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x ↦ ?_
    change F v (F v.symm (ι ℂ x)) = ι ℂ x
    rw [hF, hF, v.apply_symm_apply]
  refine ⟨AlgEquiv.ofAlgHom (F w) (F w.symm) (hinv w) (hinv w.symm), ?_⟩
  intro x
  exact hF w x

end BMSZ.Counting.Continuation.AV.LieData
