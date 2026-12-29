import CombUnipotent.Howe.ProjectionColumns

/-!
# Full and iterated integral agreement at a zero orbit

This gives actual nonvanishing and the signed cycle of every
integral history in this range. No central character hypothesis
enters the argument.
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

open Orbit.MYD _root_.ACResult
variable {ys : DualPart} (p : Paint ys)

theorem assigned_of_passes (P : Choices) (h : Passes p)
    (hf : (paintCycles p).has (operators (row_rep P p)) p.cycle)
    {i : Index} (a : Iterates p i) :
    (paintCycles p).has (operators (repAt p i)) p.cycle := by
  obtain ⟨l⟩ := (a.agrees_iff P).mp ((passes_full P p h).2.trans ((integral_iff p _).mp a))
  exact match_reading (paintCycles p) l hf

theorem compact_integral_cycle [CompactSpace (groupAt p.kind p.sign).G]
    {i : Index} (a : Iterates p i) :
    (paintCycles p).has (operators (repAt p i)) p.cycle :=
  assigned_of_passes p standard (passes_compact_target p) (compact_cycle standard p) a

variable (hc : HasColumns (0 : Module.End ℂ (groupAt p.kind p.sign).V) (SquareRoot.orbit p))
include hc

theorem zero_history (P : Choices) :
    Passes p ∧ (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  cases ys with
  | nil => exact ⟨trivial,seed_cycle P p⟩
  | cons x xs =>
    have := zero_predecessor p hc
    exact ⟨passes_compact_all p,zero_full p P hc⟩

theorem zero_integral_cycle {i : Index} (a : Iterates p i) :
    (paintCycles p).has (operators (repAt p i)) p.cycle :=
  assigned_of_passes p standard (zero_history p hc standard).1 (zero_history p hc standard).2 a

theorem zero_visible {X : Action (groupAt p.kind p.sign).G}
    (M : Invariant (operators X)) : Visible (X := X) (paintCycles p) M := by
  intro N hN c h
  have := layer_nonzero M N hN.1
  obtain ⟨F,g,k⟩ := zero_orbit_points p hc h
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr (Homogeneous.paint_ne p)
  have hl := weak_point (Homogeneous.paint_multiplicity p) hx
  obtain ⟨a,b⟩ := k (forgetPoint x) (by rw [hl]; exact zero_lt_one)
  have := g.good
  have hn := (paintedRanks p).nonzero (painted_read p h F g) a b
  intro e
  exact hn (by rw [e,map_zero])

theorem zero_row (P : Choices) :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧ row P p = integralRow p ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨h,v⟩ := zero_history p hc P
  obtain ⟨a,b,c,d⟩ := passes_analytic P p h
  exact ⟨a,b,c,d,(passes_full P p h).2,v⟩

end BMSZ.Theory.Paper.Howe
