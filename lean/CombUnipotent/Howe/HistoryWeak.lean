import CombUnipotent.Howe.HistoryKernels

/-!
# H5 from the weak lower estimate

Fix the first arrow before choosing an open quotient map on the smooth
spaces. The conclusion also retains the restriction of each such map
to the actual finite parts.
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
  {i : Index} {v : MarkedCycle}

theorem history_of_weak_lower (h : AlgebraicHistory p A) (hi : Iterates p i)
    (hv : (paintCycles p).has (operators (repAt p i)) v)
    (lower : MYD.forget p.cycle ≤ MYD.forget v) :
    let O := SquareRoot.orbit p
    let C := Mixed.classes (rowCover (groupAt p.kind p.sign)) O
    v = p.cycle ∧ (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (∀ F : HC.Filtration A.M, F.Marks O p.cycle) ∧
    ∃ (T : HC (rowCover (groupAt p.kind p.sign)) (rowPart (row_rep P p)))
      (a : HC.Projection A.M T),
      (∀ Y : HC.Filtration T, Y.Marks O p.cycle) ∧
      (∀ K : HC.Filtration (HC.sub a.respects.ker), K.Marks O 0 ∧ C.value K.good.graded = 0) ∧
    ∀ f : (row_rep P p).V →L[ℂ] (repAt p i).V,
      (row_rep P p).Intertwines (repAt p i) f → Function.Surjective f →
      ∃ (R : HC (rowCover (groupAt p.kind p.sign)) (rowPart (repAt p i)))
        (b : HC.Projection T R),
        (∀ z, (b.p z).val = f z.val) ∧
        (∀ I : HC.Filtration R, I.Marks O p.cycle) ∧
        ∀ K : HC.Filtration (HC.sub b.respects.ker), K.Marks O 0 ∧ C.value K.good.graded = 0 := by
  have e := iterates_of_weak_lower hi hv lower
  subst v
  obtain ⟨hh,hw⟩ := history_equality P h hi hv
  obtain ⟨hl,_,T,hT,ht,a,_,_,_,hQ⟩ := h.projections P
  have hy := ht.marked_cycle (row_smooth P p) hw
  obtain ⟨F⟩ := HC.filtration_nonempty hl
  obtain ⟨Y⟩ := HC.filtration_nonempty hT
  refine ⟨rfl,hw,hh,T,a,hy,a.zero_marks (hh F) (hy Y),?_⟩
  intro f he ho
  obtain ⟨R,_,hr,b,_,hf,_,_⟩ := (hQ i hi).2 f he ho
  exact ⟨R,b,hf,hr.marked_cycle hi.smooth hv,(history_kernels P h hi hv ht hr a b).2⟩

end BMSZ.Theory.Paper.Howe
