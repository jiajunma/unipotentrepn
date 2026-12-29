import CombUnipotent.Howe.WeylRealVelocity
import CombUnipotent.Howe.WeylSchwartz
import CombUnipotent.Analysis.NativePolynomialModel

/-!
# The two real one-parameter actions on the given oscillator

Here the skew generator is an arbitrary real matrix. The formula
on the domain uses the inverse curve, hence the minus sign in the
target Lie action.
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
variable (P : SchrödingerPair S A)

def realSourceLine (d : A.CoverData) (Y : real A.space) : Line P.model.basis where
  move t := P.ω.atPoint (1,motion d (toTangent A Y) t)
  one v := by rw [(GoodOscillator.direction d _).zero]; exact P.ω.one _
  add t s v := by
    rw [(GoodOscillator.direction d _).add]
    simpa using P.ω.mul (1,motion d (toTangent A Y) t) (1,motion d (toTangent A Y) s) v
  strong u := (P.ω.strong u).comp
    (continuous_const.prodMk (GoodOscillator.direction d (toTangent A Y)).cont)
  phase t := Symplectic.pair P.model.howe 1 (A.native.defining.data.rep
    (motion d (toTangent A Y) t))
  zero := by rw [(GoodOscillator.direction d _).zero,map_one]; rfl
  cover t x z := by simpa only [map_one] using
    P.model.implements (1,motion d (toTangent A Y) t) x z
  Z := pushSource S.V Y.val
  lie := by erw [pushSource_eq]; exact lie_mem P.model.howe S.space.g.zero_mem Y.prop.1
  diff f L := defining_velocity d Y ((L.comp (LinearMap.applyₗ f)).comp (pushSource S.V))

def realTargetLine (d : S.CoverData) (Y : real S.space) : Line P.model.basis where
  move t := P.ω.atPoint (motion d (toTangent S Y) t,1)
  one v := by rw [(GoodOscillator.direction d _).zero]; exact P.ω.one _
  add t s v := by
    rw [(GoodOscillator.direction d _).add]
    simpa using P.ω.mul (motion d (toTangent S Y) t,1) (motion d (toTangent S Y) s,1) v
  strong u := (P.ω.strong u).comp
    ((GoodOscillator.direction d (toTangent S Y)).cont.prodMk continuous_const)
  phase t := Symplectic.pair P.model.howe (S.native.defining.data.rep
    (motion d (toTangent S Y) t)) 1
  zero := by rw [(GoodOscillator.direction d _).zero,map_one]; rfl
  cover t x z := by simpa only [map_one] using
    P.model.implements (motion d (toTangent S Y) t,1) x z
  Z := pushTarget A.V Y.val
  lie := by erw [pushTarget_eq]; exact lie_mem P.model.howe Y.prop.1 A.space.g.zero_mem
  diff f L := by
    let B : Module.End ℂ S.V →ₗ[ℂ] ℂ := (L.comp (LinearMap.applyₗ f)).comp
      (LinearMap.llcomp ℂ S.V S.V A.V).flip
    have gi (t : ℝ) : motion d (toTangent S Y) (-t) = (motion d (toTangent S Y) t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← (GoodOscillator.direction d _).add,neg_add_cancel,(GoodOscillator.direction d _).zero]
    have ht := (defining_velocity d Y B).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
    simp only [Function.comp_def,Pi.neg_apply,gi,map_inv,neg_smul,one_smul] at ht
    erw [pushTarget_eq,lie_apply,LinearMap.zero_comp,zero_sub,map_neg]
    exact ht

end BMSZ.Theory.Paper.Howe
