import CombUnipotent.Howe.WeylCenterTest

/-!
# The full intersection on the original real oscillator actions

Use both actual algebra maps. This is an unconditional statement
for every normalized pair and all compatible real Lie presentations,
without any parametrization of the centers or rank inequality.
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
open CenterTransfer
variable {B B' : Type} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  (v : Realization S D) (v' : Realization A D')
variable (P : SchrödingerPair S A)

theorem left_chart_action :
    v.action (weak_left P) = (schrodingerTarget P).comp (complexChart v).toAlgHom := by
  apply AlgHom.ext
  intro x
  change targetDiff P v.cover (v.iso x) = schrodingerTarget P (toMatrix v.cover (v.iso x))
  rw [target_is_weyl]
  rfl

theorem right_chart_action :
    v'.action (weak_right P) = (schrodingerSource P).comp (complexChart v').toAlgHom := by
  apply AlgHom.ext
  intro x
  change sourceDiff P v'.cover (v'.iso x) = schrodingerSource P (toMatrix v'.cover (v'.iso x))
  rw [source_is_weyl]
  rfl

theorem real_intersection :
    (realInvariants v).map (v.action (weak_left P)) =
      (v.action (weak_left P)).range ⊓ (v'.action (weak_right P)).range ∧
    (realInvariants v').map (v'.action (weak_right P)) =
      (v.action (weak_left P)).range ⊓ (v'.action (weak_right P)).range := by
  rw [left_chart_action,right_chart_action,realInvariants_image,realInvariants_image,
    complexChart_range,complexChart_range]
  exact schrodinger_intersection P

theorem real_images :
    (realInvariants v).map (v.action (weak_left P)) =
      (realInvariants v').map (v'.action (weak_right P)) :=
  (real_intersection v v' P).1.trans (real_intersection v v' P).2.symm

end BMSZ.Theory.Paper.Howe
