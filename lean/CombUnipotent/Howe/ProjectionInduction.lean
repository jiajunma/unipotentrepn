import CombUnipotent.Howe.ProjectionCompact

/-!
# From the two cycle estimates to integral tests throughout a history

A family of paintings closed under deletion needs geometric input
only at its noncompact pairs. It suffices to verify the estimates
for one normalization and one Haar measure. The resulting assertion
about the open projection holds for every choice.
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


variable (P : Choices) {xs : DualPart} (A : ∀ {ys : DualPart}, Paint ys → Prop)
  (tail : ∀ {y ys} (q : Paint (y :: ys)), A q → A q.tail)
  (estimates : ∀ {y ys} (q : Paint (y :: ys)), A q →
    ¬ CompactSpace (SourceGroup q).G → ¬ CompactSpace (TargetGroup q).G →
    (row_rep P q.tail).Simple → Unitarizable (row_rep P q.tail) →
    HasOrder (cover q.tail.kind q.tail.sign) (row_rep P q.tail) (order q.tail) →
    row P q.tail = integralRow q.tail →
    ∀ D : StepData q (P (row_pair q)) (prior P q) (SourceGroup q).dg,
    0 < D.c → D.InputBound (order q.tail) →
    Overconvergent (TargetGroup q) (SourceGroup q) (inputAction q (prior P q)) D.J →
    (∃ v, (rowCycles q).has (operators (row_rep P q)) v ∧ v ≤ q.cycle) ∧
    (∃ w, (rowCycles q).has (operators (afterIntegral q D)) w ∧ q.cycle ≤ w) ∧
    Visible (X := row_rep P q) (rowCycles q) (rowKernel P q D))

include tail estimates

theorem passes_of_bounds (p : Paint xs) (h : A p) : Passes p := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    by_cases hs : CompactSpace (SourceGroup p).G
    · exact passes_compact_all p
    by_cases ht : CompactSpace (TargetGroup p).G
    · exact passes_compact_target p
    have t := ih p.tail (tail p h)
    obtain ⟨s,u,_,a⟩ := passes_analytic P p.tail t
    have r := (passes_full P p.tail t).2
    obtain ⟨D,hc,hb,ho⟩ := row_exists P p (P (row_pair p)) (SourceGroup p).dg a
    obtain ⟨⟨v,hf,le⟩,⟨w,hi,ge⟩,hd⟩ := estimates p h hs ht s u a r D hc hb ho
    have n := (painted_bounds P p D hf hi le ge).2.2
    obtain ⟨_,_,_,_,_,_,b,_⟩ := painted_projection P p D s u a hf hi n hd (le.trans ge)
    have e := painted_label P p D r hf hi hd (le.trans ge)
    obtain ⟨F,_,_⟩ := integral_data p (standard (row_pair p)) (SourceGroup p).dg
    exact (passes_step p F).mpr ⟨t,(integral_tests_full p P r F).mpr ⟨b,e⟩⟩

theorem projection_induction (R : Choices) (p : Paint xs) (h : A p) :
    (row_rep R p).Simple ∧ Unitarizable (row_rep R p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep R p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep R p) (order p) ∧ row R p = integralRow p := by
  have t := passes_of_bounds P A tail estimates p h
  obtain ⟨s,u,g,a⟩ := passes_analytic R p t
  exact ⟨s,u,g,a,(passes_full R p t).2⟩

end BMSZ.Theory.Paper.Howe
