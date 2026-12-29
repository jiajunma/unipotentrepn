import CombUnipotent.Howe.WeylDense
import CombUnipotent.Howe.CenterNative

/-!
# Compact skew matrices in the actual differentiated oscillator

The test curve can use the chart of the normalized pair even when
the real enveloping algebra is presented in a different chart.
Its tangent is the same matrix.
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

abbrev skewImage {E : Type} [AddCommGroup E] [Module ℂ E]
    (Q : complexUEA S →ₐ[ℂ] Module.End ℂ E) :
    matrixLie S.space →ₗ[ℂ] Module.End ℂ E :=
  Q.toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

variable (P : SchrödingerPair S A)

theorem target_compact_test (d : S.CoverData)
    (Y : real S.space) (h : S.space.theta Y.val = Y.val) (u : Analysis.Model P.dim) :
    skewImage (S := S) (schrodingerTarget P) ⟨Y.val,Y.prop.1⟩ u =
      WeakAction.operator d (weak_left P) (toTangent S Y) u := by
  have hg : skewImage (S := S) (schrodingerTarget P) ⟨Y.val,Y.prop.1⟩ =
      quad P.model.basis (pushTarget A.V Y.val) := by
    erw [pushTarget_eq]
    exact targetWeyl_gen P.model.howe (schrodingerCCR P) ⟨Y.val,Y.prop.1⟩
  erw [hg]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact (realLine_test P _ (compact_target_derives P Y h) u L).unique
    (WeakAction.along_test d (weak_left P) u L
      (GoodOscillator.direction P.target (toTangent S Y))
      (X := toTangent S Y) (GoodOscillator.velocity P.target (toTangent S Y)))

theorem source_compact_test (d : A.CoverData)
    (Y : real A.space) (h : A.space.theta Y.val = Y.val) (u : Analysis.Model P.dim) :
    skewImage (S := A) (schrodingerSource P) ⟨Y.val,Y.prop.1⟩ u =
      WeakAction.operator d (weak_right P) (toTangent A Y) u := by
  have hg : skewImage (S := A) (schrodingerSource P) ⟨Y.val,Y.prop.1⟩ =
      quad P.model.basis (pushSource S.V Y.val) := by
    erw [pushSource_eq]
    exact sourceWeyl_gen P.model.howe (schrodingerCCR P) ⟨Y.val,Y.prop.1⟩
  erw [hg]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact (realLine_test P _ (compact_source_derives P Y h) u L).unique
    (WeakAction.along_test d (weak_right P) u L
      (GoodOscillator.direction P.source (toTangent A Y))
      (X := toTangent A Y) (GoodOscillator.velocity P.source (toTangent A Y)))

end BMSZ.Theory.Paper.Howe
