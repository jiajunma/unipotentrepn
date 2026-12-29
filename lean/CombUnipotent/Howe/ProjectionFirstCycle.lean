import CombUnipotent.Howe.ProjectionSingleton
import CombUnipotent.Howe.ProjectionParity

/-!
# The full marked cycle of every first row

For a metaplectic target, both choices on the orthogonal line give
an infinite-dimensional lift. A nonzero signed open coefficient
together with the upper bound fixes the marking and its multiplicity.
The remaining first rows have zero orbit.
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

open Orbit.MYD _root_.ACResult DualPart Counting

variable {x : ℕ} {xs : DualPart}

theorem rank_one_cycle (p : Paint (x :: xs))
    (small : (SourceGroup p).sig.dim ≤ bvExtra (x :: xs) (root p.kind) + 1)
    (one : ∃ E, p.cycle = MYD.generator E)
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : (TargetGroup p).G →* (X →L[ℂ] X)} {v : MarkedCycle}
    (h : (paintCycles p).has t v) (le : v ≤ p.cycle) (hi : ¬ FiniteDimensional ℂ X) :
    v = p.cycle := by
  obtain ⟨j,_,hj⟩ := rank_one_positive p small h hi
  obtain ⟨E,e⟩ := one
  rw [e] at le ⊢
  apply singleton_squeeze ((paintCycles p).effective h) le
  intro hz
  simp [hz] at hj

variable (P : Choices) (p : Paint [x])

theorem metaplectic_first (k : p.kind = .M) :
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨v,h,le⟩ := full_upper P p
  have sm := (first_source p).trans (Nat.le_add_left 1 (bvExtra [x] (root p.kind)))
  have e := rank_one_cycle p sm (metaplectic_generator p k) h le (first_infinite p P k)
  exact e ▸ h

theorem first_cycle :
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  by_cases k : p.kind = .M
  · exact metaplectic_first P p k
  exact linear_first P p k

theorem first_integral_cycle {i : Index} (a : Iterates p i) :
    (paintCycles p).has (operators (repAt p i)) p.cycle :=
  assigned_of_passes p standard (passes_first p) (first_cycle standard p) a

theorem first_open_points {i : Index} (a : Iterates p i)
    (F : Layers (TargetGroup p).V (repAt p i).V)
    (g : Layers.Good (paintedPaths p) (TargetGroup p).native.K.subtype
      (operators (repAt p i)) F) : AllPoints p F :=
  (points_iff p (first_integral_cycle p a) le_rfl F g).mpr rfl

theorem first_history :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧ row P p = integralRow p ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨a,b,c,d⟩ := passes_analytic P p (passes_first p)
  exact ⟨a,b,c,d,(passes_full P p (passes_first p)).2,first_cycle P p⟩

end BMSZ.Theory.Paper.Howe
