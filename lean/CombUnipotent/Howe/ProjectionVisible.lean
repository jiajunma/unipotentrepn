import CombUnipotent.Howe.ProjectionEquations

/-!
# Detection for the smooth row from the central quotient bound

Use one realization on the smooth row. Every nonzero layer
inherits its central equations and has a nonzero top cycle. Neither
the original annihilator nor the annihilator of the layer has to
be primitive after forgetting the compact group.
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

open BMSZ.AC Theory.GoodOscillator Orbit.MYD _root_.ACResult
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)
  {Z : Type} {z : centerAt (atCover p) Z}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC (rowSheet p) X}
  {j : X →ₗ[ℂ] (row_rep P p).V}
  (r : RealizesFinite (atCover p) (operators (row_rep P p)) M j)
  (lo : quotientLower p (rowEquations p z))
  (hz : Infinitesimal (rowDiff P p) z.incl (z.character (x :: xs)))

include r lo

include hz in
theorem layer_cycle (U V : Invariant (operators (row_rep P p))) (h : V < U)
    {v : MarkedCycle} (hv : (paintCycles p).has (onLayer U V) v) : v ≠ 0 := by
  have a : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := a.poly
  have hn : Nontrivial (InductionStep.Layer U V) := layer_nonzero U V h
  have hd := row_compatible P p
  have d := hd.derived.stable
  obtain ⟨T,_,b⟩ := layer_realization r a (row_sheet p) U V
  exact nonzero_over_center p z b (layer_category a U V)
    (hd.subquotient d U V) (hz.subquotient d U V) hn lo hv

include hz in
theorem detects_from_lower (U : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) U :=
  fun V h _ hv ↦ layer_cycle p P r lo hz U V h.1 hv

theorem detects_history (c : (nativeModel (atCover p)).HarishChandra z)
    (t : AlongCenters p c) (U : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) U :=
  detects_from_lower p P r lo (history_character p P c t) U

end BMSZ.Theory.Paper.Howe
