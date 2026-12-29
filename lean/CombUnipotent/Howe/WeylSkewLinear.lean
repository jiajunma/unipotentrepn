import CombUnipotent.Howe.WeylSkewSplit

/-!
# Complex linear extension from the two real coordinates

Extend a real linear map out of the actual real matrix chart.
Multiplication by i rotates the pair of real coordinates.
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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  (f : realLie d →ₗ[ℝ] E)

def skewLinear : matrixLie S.space →ₗ[ℝ] E :=
  (f.coprod (I • f)).comp (skewSplit d).symm.toLinearMap

theorem skewLinear_apply (x y : realLie d) :
    skewLinear d f (skewChart d x + I • skewChart d y) = f x + I • f y := by
  rw [← skewSplit_apply,skewLinear,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rfl

theorem skewLinear_I (u : matrixLie S.space) :
    skewLinear d f (I • u) = I • skewLinear d f u := by
  obtain ⟨x,y,rfl⟩ := skew_decomposition d u
  rw [skewLinear_apply,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm,
    ← map_neg,skewLinear_apply,map_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm]

def complexLinear : matrixLie S.space →ₗ[ℂ] E where
  toFun := skewLinear d f
  map_add' := map_add _
  map_smul' c u := by
    rw [RingHom.id_apply,← Complex.re_add_im c,add_smul,mul_smul,Complex.coe_smul,
      Complex.coe_smul,map_add,map_smul,map_smul,skewLinear_I,add_smul,mul_smul]
    have he (r : ℝ) (x : E) : (r:ℂ) • x = r • x :=
      IsScalarTower.algebraMap_smul ℂ r x
    rw [he,he]

theorem complexLinear_real (x : realLie d) :
    complexLinear d f (skewChart d x) = f x := by
  have h := skewLinear_apply d f x 0
  simp only [map_zero,smul_zero,add_zero] at h
  exact h

end BMSZ.Theory.Paper.Howe
