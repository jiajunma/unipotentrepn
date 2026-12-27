import CombUnipotent.Analysis.IntegralTenBuilt

/-! # The zero group and the zero-dimensional oscillator -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}


open Module

theorem Stage.dimension_eq (S : Stage) : finrank ℂ S.V = S.sig.dim := by
  rw [← S.space.gradingSignature_sum,S.native.matched.signature]
  rfl

theorem Stage.trivial (hz : S.sig.dim = 0) (hf : Function.Injective S.native.cover.proj) :
    Subsingleton S.G := by
  have h : Subsingleton S.V := finrank_zero_iff.mp (S.dimension_eq.trans hz)
  constructor
  intro x y
  apply hf
  apply S.matrix.rep.injective
  apply Subtype.ext
  ext
  exact Subsingleton.elim _ _

theorem Theta.zero_variables (T : Theta S X x) (hz : S.sig.dim = 0) : T.l = 0 := by
  have h := T.pair.basis.e.finrank_eq
  change finrank ℂ (Symplectic.CPhase T.l) = finrank ℂ (S.V →ₗ[ℂ] A.V) at h
  simp only [CPhase,finrank_pi,finrank_linearMap,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,S.dimension_eq,hz,zero_mul] at h
  omega

theorem model_zero : Nonempty (Model 0 ≃L[ℂ] ℂ) := by
  have ev : Continuous fun f : BoundedContinuousFunction (Coord 0) ℂ ↦ f 0 :=
    continuous_eval_const _
  let e : Model 0 →L[ℂ] ℂ :=
    { toFun := fun f ↦ f 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := ev.comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Coord 0) ℂ).continuous }
  have h : Vacuum.vector 0 0 = 1 := by
    simp [Vacuum.vector_apply,Vacuum.normal,Vacuum.exponent]
  refine ⟨{ toLinearMap := e.toLinearMap
            invFun := fun z ↦ z • Vacuum.vector 0
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := e.continuous
            continuous_invFun := continuous_id.smul continuous_const }⟩
  · intro f
    ext y
    rw [Subsingleton.elim y 0]
    change f 0 * Vacuum.vector 0 0 = _
    rw [h,mul_one]
  · intro z
    change z * Vacuum.vector 0 0 = _
    rw [h,mul_one]

end InductionStep

end BMSZ.Analysis.SectionTen
