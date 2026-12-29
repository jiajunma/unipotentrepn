import CombUnipotent.Analysis.NativeRallisBoundaryExact
import CombUnipotent.Analysis.IntegralCycleFamilyWeakCokernel

/-! # Exactness of the marked cycle at a boundary quotient -/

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
  {t : U.G →* (X →L[ℂ] X)} {v : MarkedCycle}

theorem marked_zero (h : (assignment u ys).has t v)
    (he : MYD.forget v = 0) : v = 0 := by
  have hs : (MYD.forget v).support = v.support.image MYD.forgetPoint :=
    Finsupp.support_mapDomain_of_nonneg ((assignment u ys).effective h) MYD.forgetPoint
  rw [he,Finsupp.support_zero] at hs
  exact Finsupp.support_eq_empty.mp (Finset.image_eq_empty.mp hs.symm)

set_option maxHeartbeats 700000 in
/-- The quotient is effective, so the vanishing of the weak reading
kills its entire marked class. The construction also gives a good
filtration on the middle term. -/
theorem assigned_extension (hx : (assignment u ys).has t v)
    (hy : Theory.GoodOscillator.WeakAction (S := U) Y.τ)
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (j : X →L[ℂ] Y.X) (hj : ∀ g x, j (t g x) = Y.τ g (j x)) (hi : IsClosedEmbedding j)
    (hr : Supported u ys (Weak.cok (t := t) (r := Y.τ) (d := j) hj))
    (hzero : ∀ w, (Weak.actual u ys).has (Weak.cok (t := t) (r := Y.τ) (d := j) hj) w → w = 0) :
    (assignment u ys).has Y.τ v := by
  have := hx.2.1.group
  have hclosed : IsClosed (j.range : Set Y.X) := hi.isClosed_range
  have : SeparatingDual ℂ (Cokernel j) := separating_quotient hclosed
  let r := Weak.cok (t := t) (r := Y.τ) (d := j) hj
  have hmid := supported_extension u (Y := Y) (ys := ys) (r := r) (t := ⇑t)
    (w := MYD.forget v) ⟨t,v,rfl,hx,rfl⟩ hy hr j hj j.range.mkQL j.range.mkQ_surjective
    (fun _ _ ↦ rfl) (fun _ ↦ Submodule.Quotient.mk_eq_zero _)
  obtain ⟨_,ρ,w,e,hw,rfl⟩ := reading u hmid hg hy.orbit
  have eq : ρ = Y.τ := DFunLike.coe_injective e
  subst ρ
  have hd := Weak.cokernel (C := assignment u ys) (t := t) (r := Y.τ) hx hw hi hj
  have h0 := hzero (MYD.forget (w-v)) ⟨r,w-v,rfl,hd,rfl⟩
  have hsub : w = v := sub_eq_zero.mp (marked_zero hd h0)
  exact hsub ▸ hw

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
