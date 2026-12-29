import CombUnipotent.Howe.ProjectionEstimate

/-!
# Every intermediate quotient has the painted class if the endpoint does

All maps below are equivariant and open onto the indicated actions.
The assertion about their kernels concerns the top marked class.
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
variable {xs : DualPart} (P : Choices) {p : Paint xs}
  {i : Index} {X : Action (groupAt p.kind p.sign).G}

theorem between_cycles
    (h : (paintCycles p).has (operators (repAt p i)) p.cycle)
    (a : (row_rep P p).Quotient X) (b : X.Quotient (repAt p i)) :
    (paintCycles p).has (operators X) p.cycle ∧ Nontrivial X.V := by
  obtain ⟨w,hw,hw'⟩ := quotient_upper P p a
  obtain ⟨v,hv,hv'⟩ := quotient_comparison (paintCycles p) b hw
  have e : w = p.cycle := le_antisymm hw' (((paintCycles p).unique h hv).le.trans hv')
  subst w
  exact ⟨hw,Associated.nonzero hw (Homogeneous.paint_ne p)⟩

theorem between_kernel
    (h : (paintCycles p).has (operators (repAt p i)) p.cycle)
    (a : (row_rep P p).Quotient X)
    {Y : Action (groupAt p.kind p.sign).G} (b : Y.Quotient (repAt p i))
    (f : X.V →L[ℂ] Y.V) (he : X.Intertwines Y f)
    (hs : Function.Surjective f) (ho : IsOpenMap f) :
    (paintCycles p).has (restricted (operators X) f.ker
      (kernel_stable (t := operators X) (r := operators Y) (q := f) he)) 0 := by
  have q : X.Quotient Y := ⟨f,he,hs,ho⟩
  have hx := (between_cycles P h a (quotient_comp q b)).1
  have hy := (between_cycles P h (quotient_comp a q) b).1
  exact Associated.kernel_null hx hy ho hs he

theorem row_endpoint
    (hi : Iterates p i) (h : (paintCycles p).has (operators (repAt p i)) p.cycle) :
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    Nontrivial (row_rep P p).V ∧ Nontrivial (repAt p i).V ∧ (repAt p i).Simple := by
  have n := Associated.nonzero h (Homogeneous.paint_ne p)
  obtain ⟨u,hu,hb⟩ := full_upper P p
  obtain ⟨v,hv,he⟩ := quotient_comparison (paintCycles p) (hi.quotient P) hu
  have e := le_antisymm hb (((paintCycles p).unique h hv).le.trans he)
  subst u
  exact ⟨hu,Associated.nonzero hu (Homogeneous.paint_ne p),n,hi.simple_iff.mpr n⟩

end BMSZ.Theory.Paper.Howe
