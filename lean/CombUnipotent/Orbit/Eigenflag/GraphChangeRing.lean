import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Extension of scalars through the middle algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The canonical comparison on tensor products preserves each elementary tensor. -/
theorem graph_change_ring {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Algebra A K] [IsScalarTower R A K] :
  ∃ F : K ⊗[R] M →ₗ[K] K ⊗[A] M, ∀ (c : K) (x : M), F (c ⊗ₜ[R] x) = c ⊗ₜ[A] x := by
  let m : A ⊗[R] M →ₗ[A] M :=
    LinearMap.liftBaseChange A (LinearMap.id : M →ₗ[R] M)
  refine ⟨(m.baseChange K).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A K K M).symm.toLinearMap, ?_⟩
  intro c x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, m, LinearMap.liftBaseChange_tmul,
    LinearMap.id_apply, one_smul]

end BMSZ.Orbit.Eigenflag
