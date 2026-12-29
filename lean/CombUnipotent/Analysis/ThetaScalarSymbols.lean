import CombUnipotent.Analysis.ThetaScalarProjection

/-!
# The invariant quadratics in the normalized Fock coordinates

The two trace identities include the sign of the first classical space.
For the postcomposition symbol the trace passes to the other defining space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Moment Moment.Fock BMSZ.ClassicalSpace BMSZ.Howe MvPolynomial
open Complex (I)

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]
  (c : Chart P Q α β)

include c

theorem source_symbols (f : (W →ₗ[ℂ] V) → ℂ) (hf : f ∈ invariant (Q.postHowe W) 2) :
    ∃ w ∈ symbols (quadratic β α), ∀ z, eval z w = f (β z) := by
  obtain ⟨X,_,he⟩ := pure_pre c.dual
    (show (-I)*(-I) = -1 by rw [neg_mul_neg,Complex.I_mul_I]) hf
  let u : Coordinate W := P.d • (LinearMap.trace ℂ W).comp ((LinearMap.llcomp ℂ W W W).flip X)
  refine ⟨quadratic β α u,Submodule.subset_span (Set.mem_range_self u),fun z ↦ ?_⟩
  rw [← aeval_eq_eval,quadratic_eval,c.adj,
    he _ ((P.mem_polarization_iff_eigen Q _).mp (c.polarized z))]
  rfl

theorem target_symbols (f : (W →ₗ[ℂ] V) → ℂ) (hf : f ∈ invariant (P.preHowe V) 2) :
    ∃ w ∈ symbols (quadratic α β), ∀ z, eval z w = f (β z) := by
  obtain ⟨Y,_,he⟩ := pure_post c.dual
    (show (-I)*(-I) = -1 by rw [neg_mul_neg,Complex.I_mul_I]) hf
  let u : Coordinate V := P.d • (LinearMap.trace ℂ V).comp (LinearMap.llcomp ℂ V V V Y)
  refine ⟨quadratic α β u,Submodule.subset_span (Set.mem_range_self u),fun z ↦ ?_⟩
  rw [← aeval_eq_eval,quadratic_eval,c.adj,
    he _ ((P.mem_polarization_iff_eigen Q _).mp (c.polarized z))]
  change _ = P.homB Q (β z) (Y.comp (β z))
  rw [homB_apply,LinearMap.trace_comp_comm']
  rfl

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
