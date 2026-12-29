import CombUnipotent.Howe.IntegralInduction
import CombUnipotent.Howe.BetweenCycles
import CombUnipotent.Howe.HistoryWeak

/-!
# Equality for the three histories from a weighted estimate on the induced sections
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
variable {xs : DualPart} {p : Paint xs} {A : AlgebraicRow (groupAt p.kind p.sign)}
  {i : Index} (r : WeightedInduction p)
include r

theorem full_cycle_of_induction (P : Choices) :
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧ Nontrivial (row_rep P p).V := by
  have h := integral_iterates p
  have u := row_endpoint P h (integral_cycle_of_weight r h)
  exact ⟨u.1,u.2.1⟩

theorem integral_nonzero_of_induction (hi : Iterates p i) :
    Nontrivial (repAt p i).V ∧ (repAt p i).Simple :=
  (row_endpoint standard hi (integral_cycle_of_weight r hi)).2.2

theorem between_of_induction (P : Choices) (hi : Iterates p i)
    {X : Action (groupAt p.kind p.sign).G} (a : (row_rep P p).Quotient X)
    (b : X.Quotient (repAt p i)) :
    (paintCycles p).has (operators X) p.cycle ∧ Nontrivial X.V :=
  between_cycles P (integral_cycle_of_weight r hi) a b

theorem algebraic_cycle_of_induction (h : AlgebraicHistory p A) :
    Nontrivial A.V ∧ ∀ F : HC.Filtration A.M, F.Marks (SquareRoot.orbit p) p.cycle := by
  have t := integral_iterates p
  obtain ⟨e,hf⟩ := history_equality standard h t (integral_cycle_of_weight r t)
  have := Associated.nonzero hf (Homogeneous.paint_ne p)
  have hd := (row_smooth standard p).toSmoothModerate.compact_dense
  obtain ⟨x,hx⟩ := exists_ne (0 : (row_rep standard p).V)
  obtain ⟨y,hy,hy'⟩ := hd.exists_mem_open (isOpen_ne_fun continuous_id continuous_const)
    (show {x : (row_rep standard p).V | id x ≠ 0}.Nonempty from ⟨x,hx⟩)
  have : Nontrivial (rowPart (row_rep standard p)) :=
    ⟨⟨⟨y,hy⟩,0,fun e ↦ hy' (congrArg Subtype.val e)⟩⟩
  obtain ⟨_,_,_,_,_,a,_⟩ := h.projections standard
  exact ⟨a.onto.nontrivial,e⟩

theorem algebraic_kernels_of_induction (P : Choices) (h : AlgebraicHistory p A)
    (hi : Iterates p i)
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
      K.Marks (SquareRoot.orbit p) 0 ∧ C.value K.good.graded = 0) :=
  history_kernels P h hi (integral_cycle_of_weight r hi) ht hr a b

end BMSZ.Theory.Paper.Howe
