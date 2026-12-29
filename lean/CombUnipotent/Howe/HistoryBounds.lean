import CombUnipotent.Howe.AlgebraicUpper
import CombUnipotent.Howe.HistoryReading
import CombUnipotent.Howe.MarkedProjection
import CombUnipotent.Howe.ProjectionSupport

/-!
# The three ordered markings

Compare the algebraic row with any realization of the compact-finite
part of the smooth row receiving a projection. Every iterated integral
row is a quotient of that smooth row. The weak lower test can be
performed on the integral row alone.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.RootDensity Analysis.Positive.ClassicalRoots
open Theory.GoodTower Construction RowCharacters Orbit Orbit.MYD _root_.ILS
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open BMSZ.AC
open scoped BMSZ.Cayley.KS.Fibres

variable (P : Choices) {xs : DualPart} {p : Paint xs} {A : AlgebraicRow (groupAt p.kind p.sign)}

theorem history_bounds (h : AlgebraicHistory p A) :
    ∃ u w : MarkedCycle, w ≤ u ∧ u ≤ p.cycle ∧
      (∀ F : HC.Filtration A.M, F.Marks (SquareRoot.orbit p) u) ∧
      (paintCycles p).has (operators (row_rep P p)) w ∧
    ∀ i, Iterates p i → ∃ v ≤ w, (paintCycles p).has (operators (repAt p i)) v := by
  obtain ⟨u,hu,hf,hU⟩ := algebraic_upper h
  obtain ⟨hl,T,a,w,hT,_,_,hw,_,hW,_⟩ := history_reading P h
  obtain ⟨F⟩ := HC.filtration_nonempty hl
  obtain ⟨U⟩ := HC.filtration_nonempty hT
  refine ⟨u,w,a.marks_le hl hf (hU F) (hW U),hu,hU,hw,?_⟩
  intro i hi
  obtain ⟨v,hv,hle⟩ := quotient_comparison (paintCycles p) (hi.quotient P) hw
  exact ⟨v,hle,hv⟩

variable {i : Index}

theorem iterates_of_weak_lower (hi : Iterates p i) {v : MarkedCycle}
    (hv : (paintCycles p).has (operators (repAt p i)) v)
    (lower : MYD.forget p.cycle ≤ MYD.forget v) : v = p.cycle := by
  obtain ⟨w,hw,hle⟩ := iterates_upper p hi
  have e := (paintCycles p).unique hv hw
  subst w
  exact determined_by_points (Homogeneous.paint_multiplicity p) ((paintCycles p).effective hv)
    hle (fun j hj ↦ hj.trans_le (lower j))

theorem history_equality (h : AlgebraicHistory p A) (hi : Iterates p i)
    (hv : (paintCycles p).has (operators (repAt p i)) p.cycle) :
    (∀ F : HC.Filtration A.M, F.Marks (SquareRoot.orbit p) p.cycle) ∧
      (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨u,w,hu,hle,hU,hw,hV⟩ := history_bounds P h
  obtain ⟨v,hl,hv'⟩ := hV i hi
  have e := (paintCycles p).unique hv' hv
  subst v
  have eu := le_antisymm hle (hl.trans hu)
  have ew := le_antisymm (hu.trans hle) hl
  exact ⟨eu ▸ hU,ew ▸ hw⟩

end BMSZ.Theory.Paper.Howe
