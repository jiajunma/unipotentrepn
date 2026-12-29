import CombUnipotent.Howe.CenterConstant
import CombUnipotent.Howe.ProjectionTerminal
import CombUnipotent.Theory.GoodOscillatorAction

/-!
# Differentiating the two real oscillator actions on the specified covers

Use the original phase pairing and its actual normalization.
The two algebras may use any chosen finite charts of the groups.
No flag on an auxiliary space and no globalization data enter.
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

open GoodOscillator
variable {S A : ClassicalGroup}

abbrev nativeModel (d : S.CoverData) := GoodOscillator.standard d
abbrev algebraAt (d : S.CoverData) := Envelope (realLie d)
abbrev centerAt (d : S.CoverData) (Z : Type) := Center S.sig Z (algebraAt d)
variable (Q : SchrödingerPair S A)

def firstPair : FamilyBounds.First S A :=
  ⟨Q.dim,Q.ω,Q.model,fun _ ↦ ⟨Q.target.standard.line,Q.source.standard.line,Q.normalized⟩⟩

theorem weak_left : WeakAction (S := S) (Symplectic.target Q.ω).act where
  orbit u := (Q.ω.strong u).comp (continuous_id.prodMk continuous_const)
  along _ h := target_generator (firstPair Q) Q.dual h

theorem weak_right : WeakAction (S := A) (rightAction Q.ω) where
  orbit u := (Q.ω.strong u).comp (continuous_const.prodMk continuous_id)
  along _ h := source_generator (firstPair Q) Q.dual h

attribute [local instance] GoodOscillator.separates

def targetDiff (d : S.CoverData) : algebraAt d →ₐ[ℂ] Module.End ℂ (Model Q.dim) :=
  (nativeModel d).action (weak_left Q)

def sourceDiff (d : A.CoverData) : algebraAt d →ₐ[ℂ] Module.End ℂ (Model Q.dim) :=
  (nativeModel d).action (weak_right Q)

theorem target_compatible (d : S.CoverData) :
    Compatible (directions d) (Symplectic.target Q.ω).act (targetDiff Q d) :=
  (nativeModel d).compatible (weak_left Q) (GoodDirections.Generators.add d (generators d))

theorem source_compatible (d : A.CoverData) :
    Compatible (directions d) (rightAction Q.ω) (sourceDiff Q d) :=
  (nativeModel d).compatible (weak_right Q) (GoodDirections.Generators.add d (generators d))

end BMSZ.Theory.Paper.Howe
