import CombUnipotent.Orbit.Eigenflag.GraphFibreDimension
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! # The generic graph action on the base changed module -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

variable {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {ι : Type*} (e : K ⊗[R] A ≃ₐ[K] (ι → K))

/-- Extend the original action on the second tensor factor and transport
the algebra along the comparison on the generic slice. -/
def graph_base_action : (ι → K) →ₐ[K] End K (K ⊗[R] M) :=
  let a : A →ₐ[R] End R M := Algebra.lsmul R R M
  let b := (Module.End.baseChangeHom R K M).comp a
  (AlgHom.liftEquiv R K A _ b).comp e.symm.toAlgHom

theorem graph_base_action_tmul (a : A) (c : K) (x : M) :
    graph_base_action M e (e (1 ⊗ₜ[R] a)) (c ⊗ₜ[R] x) = c ⊗ₜ[R] (a • x) := by
  rw [graph_base_action,AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,AlgEquiv.symm_apply_apply,
    AlgHom.liftEquiv_tmul,one_smul]
  rfl

variable [DecidableEq ι]

/-- On the individual quotient each original coefficient acts by
evaluation on the very same branch used in the ring comparison. -/
theorem graph_slice_action (i : ι) (a : A) (c : K) (x : M) :
    c ⊗ₜ[R] (a • x) - e (1 ⊗ₜ[R] a) i • (c ⊗ₜ[R] x) ∈
      LinearMap.range (1 - graph_base_action M e (Pi.single i 1)) := by
  rw [← graph_base_action_tmul M e]
  exact graph_factor_action _ i _ _

theorem graph_slice_rank [Fintype ι] [Module.Finite R M] :
    finrank K (K ⊗[R] M) = ∑ i : ι,
      finrank K ((K ⊗[R] M) ⧸ LinearMap.range (1 - graph_base_action M e (Pi.single i 1))) :=
  graph_fibre_dimension (graph_base_action M e)

end BMSZ.Orbit.Eigenflag
