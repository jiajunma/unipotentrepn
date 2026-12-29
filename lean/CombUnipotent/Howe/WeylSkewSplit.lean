import CombUnipotent.Howe.WeylSkewChart

/-!
# Surjectivity of the complexification on every matrix chart

Split using conjugation by the prescribed real or quaternionic
structure, including either real form at rank zero.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
open Orbit.MYD _root_.ACResult Orbit.Levi
open Counting.Continuation BMSZ.Theory.Annihilator
open BMSZ.Howe BMSZ.Howe.CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] GoodOscillator.separates
open Complex (I)
variable (d : S.CoverData)

theorem skewPair_surj : Function.Surjective (skewPair d) := by
  intro u
  let Y := u.val
  let C := S.space
  have hY : Y ∈ C.g := u.prop
  have hr : Y + C.sigma Y ∈ real C := by
    refine ⟨C.g.add_mem hY (C.sigma_mem_g hY),(C.sigma_eq_iff _).mp ?_⟩
    rw [sigma_add,C.sigma_sq,add_comm]
  have hi : -I • (Y - C.sigma Y) ∈ real C := by
    refine ⟨C.g.smul_mem _ (C.g.sub_mem hY (C.sigma_mem_g hY)),(C.sigma_eq_iff _).mp ?_⟩
    rw [C.sigma_smul,sigma_sub,C.sigma_sq,map_neg,Complex.conj_I,neg_neg,neg_smul,
      ← smul_neg,neg_sub]
  let a := tangentMatrix d ⟨_,hr⟩
  let b := tangentMatrix d ⟨_,hi⟩
  have he : skewPair d (a,b) = (2:ℝ) • u := by
    apply Subtype.ext
    change (unchart d a).val + I • (unchart d b).val = (2:ℝ) • Y
    rw [show unchart d a = _ from unchart_tangent d ⟨_,hr⟩,
      show unchart d b = _ from unchart_tangent d ⟨_,hi⟩]
    change Y + C.sigma Y + I • -I • (Y - C.sigma Y) = _
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,two_smul]
    abel
  exact ⟨(2:ℝ)⁻¹ • (a,b),by rw [map_smul,he,inv_smul_smul₀ two_ne_zero]⟩

def skewSplit : (realLie d × realLie d) ≃ₗ[ℝ] matrixLie S.space :=
  LinearEquiv.ofBijective (skewPair d) ⟨skewPair_inj d,skewPair_surj d⟩

theorem skewSplit_apply (x y : realLie d) :
    skewSplit d (x,y) = skewChart d x + I • skewChart d y := rfl

theorem skew_decomposition (U : matrixLie S.space) :
    ∃ x y, skewChart d x + I • skewChart d y = U := by
  obtain ⟨⟨x,y⟩,h⟩ := skewPair_surj d U
  exact ⟨x,y,h⟩

end BMSZ.Theory.Paper.Howe
