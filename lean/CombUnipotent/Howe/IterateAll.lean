import CombUnipotent.Howe.IterateTests

/-!
# The two tests along all deletions

The tests can be checked using the standard models and chosen Haar
measures. Success on the tower gives agreement on every suffix.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {xs : DualPart} {x : ℕ} (P : Choices)

def Passes : {ys : DualPart} → Paint ys → Prop
  | [],_ => True
  | _ :: _,p => Passes p.tail ∧ ∃ D : StepData p (standard (row_pair p))
      (integralPrior p) (SourceGroup p).dg, IntegralTests p D

theorem passes_full (p : Paint xs) (h : Passes p) :
    (row_rep P p).Simple ∧ row P p = integralRow p := by
  induction xs with
  | nil =>
    exact ⟨(initial_row P p).1,(integral_start p).symm⟩
  | cons y ys ih =>
    rw [Passes] at h
    obtain ⟨hp,D,ht⟩ := h
    exact (integral_tests_full p P (ih p.tail hp).2 D).mp ht

theorem passes_step (p : Paint (x :: xs))
    {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (integralPrior p) m) :
    Passes p ↔ Passes p.tail ∧ IntegralTests p D := by
  rw [Passes]
  apply and_congr_right
  intro h
  have r := (passes_full standard p.tail h).2
  rw [integral_tests_full p standard r D]
  constructor
  · rintro ⟨F,hF⟩
    exact (integral_tests_full p standard r F).mp hF
  intro e
  obtain ⟨F,_,_⟩ := integral_data p (standard (row_pair p)) (SourceGroup p).dg
  exact ⟨F,(integral_tests_full p standard r F).mpr e⟩

theorem passes_first (p : Paint [x]) : Passes p := by
  obtain ⟨D,_,_⟩ := integral_data p (standard (row_pair p)) (SourceGroup p).dg
  exact (passes_step p D).mpr ⟨trivial,
    (integral_tests_full p standard (integral_start p.tail).symm D).mpr
      ⟨(one_row standard p).1,(integral_first standard p).symm⟩⟩

theorem passes_analytic (p : Paint xs) (h : Passes p) :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) := by
  obtain ⟨s,r⟩ := passes_full P p h
  have t : Iterates p (row P p) := (integral_iff p _).mpr r.symm
  exact ⟨s,t.unitary,t.genuine,t.bound⟩

theorem all_tests_iff :
    (∀ {ys : DualPart} (p : Paint ys), Passes p) ↔
    (∀ {ys : DualPart} (p : Paint ys), (row_rep P p).Simple ∧ row P p = integralRow p) := by
  refine ⟨fun h _ p ↦ passes_full P p (h p),?_⟩
  intro a ys p
  induction ys with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨D,_,_⟩ := integral_data p (standard (row_pair p)) (SourceGroup p).dg
    exact (passes_step p D).mpr ⟨ih p.tail,(integral_tests_full p P (a p.tail).2 D).mpr (a p)⟩

end BMSZ.Howe.SmoothTower
