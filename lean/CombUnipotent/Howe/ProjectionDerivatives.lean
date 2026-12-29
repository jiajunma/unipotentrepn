import CombUnipotent.Howe.ProjectionCharacter
import CombUnipotent.Analysis.ThetaFiltration
import CombUnipotent.Theory.GoodOscillatorRealization

/-!
# The differentiated action of a full painted row

The acting algebra is the complex envelope of the real matrix
velocities on the canonical cover. The generators and their
one-parameter groups are fixed before choosing the representation.
No transfer statement or irreducibility is needed.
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
attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

variable {ys : DualPart} (P : Choices) (p : Paint ys)

abbrev atCover := cover p.kind p.sign

abbrev rowAlgebra := Envelope (realLie (atCover p))

def rowDiff : rowAlgebra p →ₐ[ℂ] Module.End ℂ (row_rep P p).V := by
  have a : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := a.poly
  have := Moment.separating (X := (row_rep P p).V)
  exact (GoodOscillator.standard (atCover p)).action a.toSmoothModerate.weakAction

theorem row_compatible :
    Compatible (directions (atCover p)) (operators (row_rep P p)) (rowDiff P p) := by
  have a : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := a.poly
  have := Moment.separating (X := (row_rep P p).V)
  exact (GoodOscillator.standard (atCover p)).compatible a.toSmoothModerate.weakAction
    (GoodDirections.Generators.add _ (generators _))

theorem row_annihilator :
    algebraicAnn (groupAt p.kind p.sign).native.K.subtype (operators (row_rep P p))
      (rowDiff P p) = annihilator (rowDiff P p) := by
  have a : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := a.poly
  have := a.count
  exact (row_compatible P p).derived.smooth (dk := (groupAt p.kind p.sign).dk) a.complete
    (fun y ↦ (a.strong y).comp continuous_subtypeVal.inv) (groupAt p.kind p.sign).native.separates

end BMSZ.Theory.Paper.Howe
