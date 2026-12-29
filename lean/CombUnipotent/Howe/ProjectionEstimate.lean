import CombUnipotent.Howe.ProjectionTiny
import CombUnipotent.Howe.ProjectionInduction

/-!
# Upper estimates along every history

Both full and iterated integral histories have actual stabilizer
readings on the prescribed orbit. Their bounds do not require a
nonvanishing test at any previous stage.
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

open Orbit.MYD _root_.ACResult Module

variable (P : Choices) {xs : DualPart} (p : Paint xs)

theorem full_upper :
    ∃ v, (paintCycles p).has (operators (row_rep P p)) v ∧ v ≤ p.cycle := by
  induction xs with
  | nil => exact ⟨_,seed_cycle P p,le_rfl⟩
  | cons x xs ih =>
    by_cases h : (TargetGroup p).sig.dim ≤ 1
    · exact ⟨_,tiny_cycle p P h,le_rfl⟩
    obtain ⟨u,hu,hle⟩ := ih p.tail
    exact propagate_upper P p (by omega) hu hle

theorem quotient_comparison {G : Type} [Group G] {X Y : Action G}
    (C : Associated.{0} G) (q : X.Quotient Y) {u : MarkedCycle}
    (h : C.has (operators X) u) :
    ∃ v, C.has (operators Y) v ∧ v ≤ u := by
  obtain ⟨f,hf,hs,ho⟩ := q
  obtain ⟨w,v,hw,hv,e⟩ := C.exact (r := operators Y) h f ho hs hf
  exact ⟨v,hv,e.symm ▸ le_add_of_nonneg_left (C.effective hw)⟩

theorem quotient_upper {Y : Action (groupAt p.kind p.sign).G}
    (q : (row_rep P p).Quotient Y) :
    ∃ v, (paintCycles p).has (operators Y) v ∧ v ≤ p.cycle := by
  obtain ⟨u,hu,h⟩ := full_upper P p
  obtain ⟨v,hv,e⟩ := quotient_comparison (paintCycles p) q hu
  exact ⟨v,hv,e.trans h⟩

theorem iterates_upper {i : Index} (h : Iterates p i) :
    ∃ v, (paintCycles p).has (operators (repAt p i)) v ∧ v ≤ p.cycle :=
  quotient_upper standard p (h.quotient standard)

theorem integral_upper :
    ∃ v, (paintCycles p).has (operators (repAt p (integralRow p))) v ∧ v ≤ p.cycle :=
  iterates_upper p (integral_iterates p)

end BMSZ.Theory.Paper.Howe
