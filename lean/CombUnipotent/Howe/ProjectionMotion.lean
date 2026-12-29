import CombUnipotent.Howe.ProjectionAxes
import CombUnipotent.Howe.RealCompactLift
import CombUnipotent.Howe.CompactVelocity

/-!
# Comparing the compact infinitesimal actions on the two sheets

A real lifted curve has the algebraic derivative once its projection
has the prescribed velocity and its vacuum is continuous at zero. Use
the actual compact motion in the covering group.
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

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator Theory.GoodOscillator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} (d : S.CoverData)
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Theory.GoodIntegral.Generation
open scoped Matrix.Norms.Operator
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {s : Cover (ClassicalLift.Points S) S.space} (M : HC s X)

theorem along_real (hs : ClassicalCover s) (a : S.space.k) (c : ℝ → ClassicalLift.Points S)
    (hc : c 0 = 1) (hv : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate S.V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u a.val) 0)
    (x : X) (L : Module.Dual ℂ X) :
    HasDerivAt (fun t ↦ L (M.K (c t) x)) (L (M.D ⟨a.val,(S.space.mem_k.mp a.prop).1⟩ x)) 0 := by
  obtain ⟨b,hb,hw,hn,hd⟩ := M.diff a
  have he : b ((0:ℝ):ℂ) = 1 := by rw [Complex.ofReal_zero,hb]
  have ht : ContinuousAt (fun t : ℝ ↦ s.vacuum (b t)) 0 := by
    have h : ContinuousAt (fun z ↦ s.vacuum (b z)) ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero]
    exact h.comp Complex.continuous_ofReal.continuousAt
  have ha (u : Coordinate S.V) : SameVelocity (fun t ↦ u (s.rep (b t)).toLinearMap)
      (fun t ↦ u (s.rep (c t)).toLinearMap) := by
    refine ⟨by simp only [he,hc],u a.val,?_,hm u⟩
    exact HasDerivAt.comp_ofReal (e := fun z ↦ u (s.rep (b z)).toLinearMap)
      (by simpa only [Complex.ofReal_zero] using hn u)
  obtain ⟨_,_,h₁,h₂⟩ := (M.reg.coefficient x L).same_velocity hs
    (c := fun t ↦ b t) (d := c) he hc ht hv ha
  have h₃ : HasDerivAt (fun t : ℝ ↦ L (M.K (b t) x))
      (L (M.D ⟨a.val,(S.space.mem_k.mp a.prop).1⟩ x)) 0 :=
    HasDerivAt.comp_ofReal (e := fun z ↦ L (M.K (b z) x))
      (by simpa only [Complex.ofReal_zero] using hd x L)
  exact (h₁.unique h₃) ▸ h₂

def compact_motion (Y : real S.space) (h : S.space.theta Y.val = Y.val) (t : ℝ) : S.native.K :=
  ⟨motion d (toTangent S Y) t,in_compact d Y h t⟩

theorem compact_motion_zero (Y : real S.space) (h : S.space.theta Y.val = Y.val) :
    compact_motion d Y h 0 = 1 :=
  Subtype.ext (GoodOscillator.direction d (toTangent S Y)).zero

theorem motion_projects (Y : real S.space) (h : S.space.theta Y.val = Y.val)
    (hp : ∀ k : S.native.K, s.rep (ClassicalLift.compactLift d.standard.line k) =
      (S.native.defining.data.rep k.val).val)
    (hr : ∀ k : S.native.K, s.rep (ClassicalLift.compactLift d.standard.line k) ∈
      S.space.compactGroup) (u : Coordinate S.V) :
    HasDerivAt (fun z ↦ u (s.rep (ClassicalLift.compactLift d.standard.line
      (compact_motion d Y h z))).toLinearMap) (u Y.val) 0 := by
  let p : ℝ → s.realCompact := fun t ↦ ⟨_,hr (compact_motion d Y h t)⟩
  suffices m : ProjectsTo p Y.val from m.derivative u
  intro t
  change matrices S.space (s.rep (ClassicalLift.compactLift d.standard.line
    (compact_motion d Y h t))).toLinearMap = _
  rw [hp]
  exact (lifts d (toTangent S Y)).choose_spec.2 t

end BMSZ.Theory.Paper.Howe
