import CombUnipotent.Howe.HistoryBounds

/-!
# The full stabilizer classes of both kernels

An endpoint test on the weak class suffices for every compatible
filtration and every realization of the two receiving actions.
The vanishing assertion concerns the top classes of the two kernels.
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
  {i : Index}

theorem history_kernels (h : AlgebraicHistory p A) (hi : Iterates p i)
    (hv : (paintCycles p).has (operators (repAt p i)) p.cycle)
    {T : HC (rowCover (groupAt p.kind p.sign)) (rowPart (row_rep P p))}
    {R : HC (rowCover (groupAt p.kind p.sign)) (rowPart (repAt p i))}
    (ht : RealizesFinite (atCover p) (operators (row_rep P p)) T
      (rowPart (row_rep P p)).subtype)
    (hr : RealizesFinite (atCover p) (operators (repAt p i)) R
      (rowPart (repAt p i)).subtype)
    (a : HC.Projection A.M T) (b : HC.Projection T R) :
    let C := Mixed.classes (rowCover (groupAt p.kind p.sign)) (SquareRoot.orbit p)
    (∀ K : HC.Filtration (HC.sub a.respects.ker),
      K.Marks (SquareRoot.orbit p) 0 ∧ C.value K.good.graded = 0) ∧
    (∀ K : HC.Filtration (HC.sub b.respects.ker),
      K.Marks (SquareRoot.orbit p) 0 ∧ C.value K.good.graded = 0) := by
  obtain ⟨hh,hY⟩ := history_equality P h hi hv
  have hl := (h.projects P).1
  have hy := (a.length hl).2
  obtain ⟨F⟩ := HC.filtration_nonempty hl
  obtain ⟨Y⟩ := HC.filtration_nonempty hy
  obtain ⟨I⟩ := HC.filtration_nonempty (b.length hy).2
  have hm := ht.marked_cycle (row_smooth P p) hY Y
  exact ⟨a.zero_marks (hh F) hm,b.zero_marks hm (hr.marked_cycle hi.smooth hv I)⟩

end BMSZ.Theory.Paper.Howe
