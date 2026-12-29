import CombUnipotent.Analysis.ThetaScalarWeights
import CombUnipotent.Analysis.IntegralFockWitness

/-!
# The two raising steps in a closed invariant subspace

Differentiate scalar tests after passage to the Hausdorff quotient.
The source symbol carries the minus sign in the Howe action.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Moment Moment.Fock Moment.Fock.Schrodinger Symplectic Heisenberg MvPolynomial

attribute [local instance] Two.model_poly

variable {l : ℕ} {G I : Type*} [Group G] [Fintype I]
  {S : G → Model l →L[ℂ] Model l}
  {U : Submodule ℂ (Model l)} (hu : IsClosed (U : Set (Model l)))
  (hs : ∀ g x, x ∈ U → S g x ∈ U)

include hu hs

theorem quantized_mem {E V : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace E} {D : Adapted C l}
    {p : Paths V G I} {a : Coordinate V → Module.End ℂ E}
    (h : WeylAlong D p S a) (u : Coordinate V) {x : Model l} (hx : x ∈ U) :
    Quantization.quantize C (op D) (a u) x ∈ U := by
  have := separating_quotient hu
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  have hz (g) : (L.comp U.mkQL) (S g x) = 0 :=
    (congrArg L ((Submodule.Quotient.mk_eq_zero U).mpr (hs g x hx))).trans (map_zero _)
  exact (h.combine u x (L.comp U.mkQL)).trans (by simp only [hz,deriv_const,mul_zero,
    Finset.sum_const_zero])

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]
  (c : Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)
  {D : Adapted (P.howeSpace Q c.dual) l} {R : Fock.Oscillator P Q β}
  {φ : Pol ι →ₗ[ℂ] Model l} (hφ : ∀ w p, φ (R.op w p) = op D w (φ p))

include c ho hφ

theorem target_step [Algebra (Poly W) (Pol ι)] {p : Paths W G I}
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
    (ht : WeylAlong D p S (fun u ↦ lie (traceDirection P u).val 0)) :
    Step (quadratic β α) φ U := by
  intro u d f hf
  have hm := quantized_mem hu hs ht u hf
  rw [← Fock.Oscillator.realize_derived hφ c.dual _ _] at hm
  obtain ⟨B,e⟩ := Fock.Oscillator.target c ho hβ u
    (R.derived_covariance c.dual ho (traceDirection P u).prop.1 Q.g.zero_mem)
  rw [e,B.op_apply] at hm
  have he : Fock.creation u = quadratic β α u := by
    rw [Fock.creation,hβ]
    exact aeval_X _ _
  rw [he] at hm
  exact ⟨_,B.degree d f,hm⟩

theorem source_step [Algebra (Poly V) (Pol ι)] {p : Paths V G I}
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
    (ht : WeylAlong D p S (fun u ↦ lie 0 (traceDirection Q u).val)) :
    Step (quadratic α β) φ U := by
  intro u d f hf
  have hm := quantized_mem hu hs ht u hf
  rw [← Fock.Oscillator.realize_derived hφ c.dual _ _] at hm
  obtain ⟨B,e⟩ := Fock.Oscillator.source c ho hα u
    (R.derived_covariance c.dual ho P.g.zero_mem (traceDirection Q u).prop.1)
  rw [e,B.op_apply] at hm
  have he : Fock.creation u = quadratic α β u := by
    rw [Fock.creation,hα]
    exact aeval_X _ _
  rw [he,neg_mul] at hm
  refine ⟨-B.apply f.val,?_,?_⟩
  · exact (mem_restrictTotalDegree _ _ _).mp ((restrictTotalDegree ι ℂ d).neg_mem
      ((mem_restrictTotalDegree _ _ _).mpr (B.degree d f)))
  simpa only [← map_neg,neg_add,neg_neg] using U.neg_mem hm

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
