import CombUnipotent.Howe.ProjectionDerivatives
import CombUnipotent.Theory.GoodCharacterFiltered
import CombUnipotent.Analysis.IntegralCycleFamilyLeg

/-!
# Orbit data and character operations on a fixed real group

The diagram and character APIs take stages. They use the real
group, the rows, the marking and the cycle theory. Their conclusions
here are independent of the central coordinates and ideal. We use
the real velocity algebra with its scalar subalgebra and augmentation
ideal to evaluate those APIs only. All primitive ideal and central
character assertions retain their own specified data.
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

open Theory.GoodOscillator

variable {ys : DualPart} (p : Paint ys) {s : Kind}

abbrev diagramCycles (s : Kind) : Associated.{0} (groupAt s p.sign).G :=
  FamilyBounds.lines (cover s p.sign) (SquareRoot.orbit p)

def diagramStage (e : p.kind = s) : Stage where
  toClassicalGroup := groupAt s p.sign
  rows := ys
  positive := (GoodParameter.parameter p).orbit.positive
  sorted := (GoodParameter.parameter p).orbit.sorted.pairwise
  dimension := by subst s; rw [painted_dimension p,painted_signature]
  cycle := p.cycle
  cycles := diagramCycles p s
  R := Envelope (realLie (cover s p.sign))
  Z := ℂ
  dirs := directions (cover s p.sign)
  add := GoodDirections.Generators.add _ (generators _)
  neg := GoodDirections.Generators.neg _ (generators _)
  center := {
    incl := algebraMap ℂ _
    value := fun c _ ↦ c
    separates := by
      intro c c' h
      exact congrArg _ (h (List.replicate _ 0) (List.length_replicate)) }
  ideal := Ideal.span (directions (cover s p.sign)).generators

theorem diagram_realizes (e : p.kind = s) : p.Realizes (diagramStage p e) := by
  subst s
  refine ⟨rfl,?_,?_,rfl⟩
  · change (groupAt p.kind p.sign).sig.kind = _
    rw [painted_signature]
  change ((groupAt p.kind p.sign).sig.p,(groupAt p.kind p.sign).sig.q) = _
  rw [painted_signature]

theorem diagram_characters (e : p.kind = s) : CharacterLaw (diagramStage p e) :=
  GoodCharacter.law (cover s p.sign) (SquareRoot.orbit p) rfl

variable {x : ℕ} {xs : DualPart} (q : Paint (x :: xs))

theorem input_characters :
    CharacterAction (diagramStage q.tail q.dual) (pre q) (inputMap q.before) := by
  cases h : q.before
  · rw [pre_off q h]
    exact trivial_action
  obtain ⟨k,e⟩ := pre_on q h
  exact (diagram_characters q.tail q.dual).det k _ (by rw [e]; exact fun _ ↦ rfl)

theorem output_characters :
    CharacterAction (diagramStage q rfl) (post q) (outputMap q.after) := by
  cases h : q.after
  · rw [post_off q h]
    exact trivial_action
  obtain ⟨k,_,e⟩ := post_on q h
  exact (diagram_characters q rfl).grade k _ e

end BMSZ.Theory.Paper.Howe
