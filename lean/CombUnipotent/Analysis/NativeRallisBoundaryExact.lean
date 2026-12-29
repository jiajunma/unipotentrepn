import CombUnipotent.Analysis.NativeRallisBoundaryExtension
import CombUnipotent.Analysis.NativeRallisBoundaryAction

/-! # Generation and support of the middle action from the two end terms -/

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

variable {U : ClassicalGroup} (u : U.CoverData) {ys : DualPart}
  {X Z : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [IsTopologicalAddGroup Z] [T2Space Z] [SeparatingDual ℂ Z]
  {t : U.G → (X →L[ℂ] X)} {Y : Sections U} {r : U.G →* (Z →L[ℂ] Z)}

set_option maxHeartbeats 1000000 in
/-- No filtration on the middle term is part of the data. Compact
averaging lifts generators of the quotient. Exactness then supplies
the remaining generators and the annihilating power on the symbols. -/
theorem supported_extension {w : Orbit.SYD.Cycle}
    (h : (Weak.actual u ys).has t w)
    (hy : Theory.GoodOscillator.WeakAction (S := U) Y.τ)
    (b : Supported u ys r) (j : X →L[ℂ] Y.X)
    (hj : ∀ g x, j (t g x) = Y.τ g (j x))
    (q : Y.X →L[ℂ] Z) (hq : Function.Surjective q)
    (he : ∀ g y, q (Y.τ g y) = r g (q y))
    (hk : ∀ y, q y = 0 ↔ y ∈ Set.range j) :
    Supported u ys Y.τ := by
  obtain ⟨π,v,rfl,hx,_⟩ := h
  have := hx.2.1.group
  have := hx.2.1.dual
  have hY := Weak.compact_admits (A := U) hy.orbit
  have := hY.dual
  obtain ⟨M,f,m,hm,_⟩ := ranks u hx
  have a : Supported u ys π := ⟨M,f,m,hm⟩
  obtain ⟨N,n,hn⟩ := b
  have hgen := Generation.extension f n (Generation.derivative u hy)
    hx.2.1.strong hx.2.1.average hY.strong hY.average j hj q hq he
    (fun y e _ ↦ (hk y).mp e)
  obtain ⟨L,g⟩ := Generation.good (Generation.derivative u hy)
    (Generation.relations u hy) hgen
  exact ⟨L,g,extension_power u hx.2.1 hY a ⟨N,n,hn⟩ j hj q hq he hk g⟩

theorem reading (h : Supported u ys Y.τ) (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hs : ∀ y, Continuous fun g ↦ Y.τ g y) :
    ∃ z, (Weak.actual u ys).has Y.τ z := by
  obtain ⟨F,f,m,hm⟩ := h
  have ha := Weak.compact_admits (A := U) hs
  have hv : Cycle.Valid (shared U) (compact u.standard.line) ys f.compact := by
    refine Cycle.valid_iff.mpr ⟨Polarized.graded_noetherian f,⟨m,hm⟩,?_⟩
    exact graded_extension f (Weak.real_shared u) ha (U.native.paths_linear u.finite)
      (Weak.adjoint u hs) (Weak.factors u hg)
  exact ⟨_,Y.τ,_,rfl,⟨hs,ha,F,f,hv,rfl⟩,rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
