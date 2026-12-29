import CombUnipotent.Analysis.NativeRallisBoundaryRank
import CombUnipotent.Theory.GoodIntegralGeneratedClosed

/-! # Powers of the orbit ideal on an extension of smooth actions -/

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
  {t : U.G →* (X →L[ℂ] X)} {Y : Sections U} {r : U.G →* (Z →L[ℂ] Z)}

variable [IsTopologicalAddGroup X]

theorem Supported.all {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [SeparatingDual ℂ X] {t : U.G → X →L[ℂ] X}
    (h : Supported u ys t) {L : Layers U.V X}
    (g : Layers.Good (U.native.paths u.finite) U.native.K.subtype t L) :
    ∃ n, power L.Gr (Polarized.output U.space ys) n = ⊥ := by
  obtain ⟨M,f,n,hn⟩ := h
  exact Layers.compare_nilpotent (g.act_eq f) hn g f

set_option maxHeartbeats 1000000 in
/-- Compute the exponent on any good filtration of the middle action.
The left term is allowed to map onto the kernel with nontrivial kernel. -/
theorem extension_power
    (hx : Layers.Admits U.dk U.native.K.subtype t)
    (hy : Layers.Admits U.dk U.native.K.subtype Y.τ)
    (a : Supported u ys t) (b : Supported u ys r)
    (j : X →L[ℂ] Y.X) (hj : ∀ g x, j (t g x) = Y.τ g (j x))
    (q : Y.X →L[ℂ] Z) (hq : Function.Surjective q)
    (he : ∀ g y, q (Y.τ g y) = r g (q y))
    (hk : ∀ y, q y = 0 ↔ y ∈ Set.range j)
    {L : Layers U.V Y.X}
    (g : Layers.Good (U.native.paths u.finite) U.native.K.subtype Y.τ L) :
    ∃ n, power L.Gr (Polarized.output U.space ys) n = ⊥ := by
  have := hx.dual
  have := hy.dual
  obtain ⟨A,ha,f⟩ := g.explicit_image hy.strong hy.average q hq he
  have hu := L.preserves_ker q.toLinearMap A.act ha
  have hU := g.cut_good q.isClosed_ker (kernel_stable he) hu
  have hv := (hy.subspace q.ker q.isClosed_ker (kernel_stable he)).dual
  let J := j.codRestrict q.ker (fun x ↦ LinearMap.mem_ker.mpr
    ((hk _).mpr (Set.mem_range_self x)))
  have hJ (l x) : J (t l x) = restricted Y.τ q.ker (kernel_stable he) l (J x) :=
    Subtype.ext (hj l x)
  have hj' : Function.Surjective J := by
    intro y
    obtain ⟨x,e⟩ := (hk y.val).mp (LinearMap.mem_ker.mp y.prop)
    exact ⟨x,Subtype.ext e⟩
  obtain ⟨M,s,m,hm⟩ := a
  obtain ⟨N,z,p,hp⟩ := s.image hx.strong hx.average J hj' hJ
  have hN : Supported u ys (restricted Y.τ q.ker (kernel_stable he)) :=
    ⟨N,z,m,Cycle.power_iff.mpr ((Cycle.power_iff.mp hm).trans (annihilator_surj p hp))⟩
  obtain ⟨l,hl⟩ := hN.all u hU
  obtain ⟨n,hn⟩ := b.all u f
  exact ⟨l+n,Cycle.power_iff.mpr (extension_exponent (L.cut_maps _ hu).induced
    (L.maps _ _ ha).induced (L.graded_exact _ _ ha).symm.le _
    l n (Cycle.power_iff.mp hl) (Cycle.power_iff.mp hn))⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
