import CombUnipotent.Analysis.NativeRallisBoundaryOffTop

/-! # Comparison on the middle action via all quotients of a given family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests Theory.GoodIntegral
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {U : ClassicalGroup} {ys : DualPart} {u : U.CoverData} {Y : Sections U}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {P : Type} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  {s : U.G → P →L[ℂ] P}
  (hu : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [SeparatingDual ℂ V] (r : U.G → V →L[ℂ] V)
    (p : P →L[ℂ] V), Function.Surjective p → (∀ g z, p (s g z) = r g (p z)) →
      Supported u ys r ∧ ∀ w, (Weak.actual u ys).has r w → w = 0)

include hu

theorem compare_marked {t : U.G →* (X →L[ℂ] X)} {x : MarkedCycle}
    (hx : (assignment u ys).has t x)
    (hy : Theory.GoodOscillator.WeakAction (S := U) Y.τ)
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hq : ThirdQuotient t Y.τ s) :
    (assignment u ys).has Y.τ x := by
  obtain ⟨j,hj,hi,_,_,_,_,p,hp,_,hep⟩ := hq
  have hclosed : IsClosed (j.range : Set Y.X) := hi.isClosed_range
  have : SeparatingDual ℂ (Cokernel j) := separating_quotient hclosed
  let r := Weak.cok (t := t) (r := Y.τ) (d := j) hj
  have hr := hu (V := Cokernel j) (⇑r) p hp hep
  exact assigned_extension (Y := Y) (u := u) hx hy hg j hj hi hr.1 hr.2

theorem compare_weak {t : U.G → X →L[ℂ] X} {α : Orbit.SYD.Cycle}
    (hx : (Weak.actual u ys).has t α)
    (hy : Theory.GoodOscillator.WeakAction (S := U) Y.τ)
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hq : ThirdQuotient t Y.τ s) :
    (Weak.actual u ys).has Y.τ α := by
  obtain ⟨τ,x,rfl,hxx,rfl⟩ := hx
  have a := compare_marked (Y := Y) (u := u) (s := s) hu (t := τ) (x := x) hxx hy hg hq
  exact ⟨Y.τ,x,rfl,a,rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
