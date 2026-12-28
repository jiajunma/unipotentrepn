import CombUnipotent.Theory.GoodOscillatorRealization

/-! # The complex span of the real tangent is a Lie algebra of generators -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.RootDensity
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} (v : Realization S D)

namespace Realization

def element (X : realLie v.cover) : B := v.iso.symm (inclusion (realLie v.cover) X)

theorem element_lie (X Y : realLie v.cover) :
    v.element ⁅X,Y⁆ = v.element X * v.element Y - v.element Y * v.element X := by
  rw [element,LieHom.map_lie,LieRing.of_associative_ring_bracket,map_sub,map_mul,map_mul]
  rfl

theorem element_negative (X : realLie v.cover) : v.antipode.op (v.element X) = -v.element X := by
  change v.iso.symm (reversal _ (v.iso (v.element X))) = _
  rw [element,AlgEquiv.apply_symm_apply,reversal_inclusion,map_neg]

def tangent : Submodule ℂ B := Submodule.span ℂ (Set.range v.element)

theorem generator_mem (r : D.generators) : r.val ∈ v.tangent := by
  obtain ⟨X,hx,_⟩ := v.velocity r
  exact Submodule.subset_span ⟨X,by rw [element,← hx,AlgEquiv.symm_apply_apply]⟩

theorem skew_tangent {x : B} (hx : x ∈ v.tangent) : v.antipode.op x = -x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨X,rfl⟩ := h
    exact v.element_negative X
  | zero => rw [map_zero,neg_zero]
  | add x y _ _ h k => rw [map_add,h,k,neg_add]
  | smul c x _ h => rw [map_smul,h,smul_neg]

theorem tangent_bracket {x y : B} (hx : x ∈ v.tangent) (hy : y ∈ v.tangent) :
    x*y-y*x ∈ v.tangent := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y,rfl⟩ := hy
      rw [← v.element_lie]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => simp
    | add x y _ _ h k =>
      rw [mul_add,add_mul,add_sub_add_comm]
      exact v.tangent.add_mem h k
    | smul c x _ h =>
      rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
      exact v.tangent.smul_mem c h
  | zero => simp
  | add x y _ _ h k =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact v.tangent.add_mem h k
  | smul c x _ h =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
    exact v.tangent.smul_mem c h

theorem tangent_generates : Algebra.adjoin ℂ (v.tangent : Set B) = ⊤ :=
  top_unique (D.span.ge.trans (Algebra.adjoin_mono fun x hx ↦ v.generator_mem ⟨x,hx⟩))

end Realization

end BMSZ.Theory.GoodOscillator
