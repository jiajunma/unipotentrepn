import CombUnipotent.Howe.ProjectionPoints

/-!
# The remaining inputs from Lemmas 10.7 and 10.8

The center and the candidate ideal are explicit arguments. The
calculation of the weak cycle on every good filtration is supplied
here. The two assertions about annihilators and the prescribed
infinitesimal character are separate hypotheses.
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

open Theory.GoodOscillator Orbit.MYD _root_.ACResult
variable {ys : DualPart} (p : Paint ys) {Z : Type}
  (z : Center (groupAt p.kind p.sign).sig Z (rowAlgebra p)) (I : Set (rowAlgebra p))

def centralStage : Stage :=
  { diagramStage p rfl with Z := Z, center := z, ideal := I }

theorem central_realizes : p.Realizes (centralStage p z I) :=
  let h := diagram_realizes p rfl
  ⟨h.rows,h.kind,h.sign,h.cycle⟩

theorem central_primitive
    (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p)) :
    Primitive (paintCycles p) (directions (atCover p)) (groupAt p.kind p.sign).native.K.subtype
      z.incl (z.character ys) I (paintedPaths p) (paintedRanks p) :=
  ⟨fun h F g ↦ painted_read p h F g,pr.bk,pr.vogan⟩

variable (P : Choices)
  (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
  (hz : Infinitesimal (rowDiff P p) z.incl (z.character ys))
include pr hz

theorem central_visible (M : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) M := by
  have a : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := a.poly
  exact visible_of_primitive (X := row_rep P p)
    (central_primitive p z I pr) (row_compatible P p) hz M

theorem central_simple (s : (row_rep P p).Simple) :
    annihilator (rowDiff P p) = I ∧
    ∃ v, (paintCycles p).has (operators (row_rep P p)) v ∧ v ≠ 0 ∧ v ≤ p.cycle := by
  obtain ⟨v,hv,h⟩ := full_upper P p
  have a : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := a.poly
  have he := (central_primitive p z I pr).algebraic hv s.1 s.2 (row_compatible P p) hz
  exact ⟨(row_annihilator P p).symm.trans he.1,v,hv,he.2,h⟩

end BMSZ.Theory.Paper.Howe
