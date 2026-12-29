import CombUnipotent.Howe.WeylSkewEnvelope

/-!
# The two differentiated operators are the original Weyl operators

This is an equality of algebra maps on the entire Schwartz space,
simultaneously for every choice of the two real covering charts.
The polarization and the lift are those of the given normalized
Schrödinger pair.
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

variable (P : SchrödingerPair S A)

theorem target_is_weyl (d : S.CoverData) :
    targetDiff P d = (schrodingerTarget P).comp (toMatrix d) := by
  obtain ⟨ι,_,α,β,R,_,C,ho,_⟩ := P.polynomial_model
  obtain ⟨T⟩ := (P.native_axes C R ho).2
  symm
  refine skew_envelope d (weak_left P) _ T.diff ?_ (target_compact_test P d)
  intro b
  exact (targetWeyl_gen P.model.howe (schrodingerCCR P)
    ⟨(traceDirection S.space b).val,(traceDirection S.space b).prop.1⟩).trans
    (T.act b).symm

theorem source_is_weyl (d : A.CoverData) :
    sourceDiff P d = (schrodingerSource P).comp (toMatrix d) := by
  obtain ⟨ι,_,α,β,R,_,C,ho,_⟩ := P.polynomial_model
  obtain ⟨T⟩ := (P.native_axes C R ho).1
  symm
  refine skew_envelope d (weak_right P) _ T.diff ?_ (source_compact_test P d)
  intro b
  exact (sourceWeyl_gen P.model.howe (schrodingerCCR P)
    ⟨(traceDirection A.space b).val,(traceDirection A.space b).prop.1⟩).trans
    (T.act b).symm

end BMSZ.Theory.Paper.Howe
