import CombUnipotent.Analysis.IntegralMarkTraceProjection

/-! # Joint Lie algebra and both stabilizer projections -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


theorem deleted_perfect (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) : Perfect (deleted D f) := by
  intro x hx hz
  apply compact_perfect D _ hx.1
  intro y hy
  have hh := hz _ (proj_block hk hd hf hy)
  rw [mul_assoc,(proj_deleted hk hx).1,mul_assoc,trace_mul_comm ℂ (proj hk),mul_assoc,
    (proj_deleted hk hx).2] at hh
  exact hh

structure Joint (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W)
    (p : Module.End ℂ V) (q : Module.End ℂ W) : Prop where
  left : p ∈ C.k
  right : q ∈ D.k
  fixed : ∀ x, q (f x) = f (p x)

namespace Joint

variable (m : Joint C D f p q)

include m
omit [FiniteDimensional ℂ W]

theorem adjoint (y : W) : C.bilAdjoint D f (q y) = p (C.bilAdjoint D f y) := by
  apply C.form_ext_right
  intro x
  rw [C.bilAdjoint_spec,eq_neg_of_add_eq_zero_right (m.left.1 x _),C.bilAdjoint_spec,
    ← m.fixed]
  exact eq_neg_of_add_eq_zero_right (m.right.1 _ _)

theorem first : p ∈ central C (C.momentLeft D f) := by
  rw [mem_central]
  refine ⟨m.left,show _ * _ = _ * _ from ?_⟩
  ext x
  change p (C.bilAdjoint D f (f x)) = C.bilAdjoint D f (f (p x))
  rw [← m.adjoint,m.fixed]

theorem second : q ∈ central D (C.momentRight D f) := by
  rw [mem_central]
  refine ⟨m.right,show _ * _ = _ * _ from ?_⟩
  ext x
  change q (f (C.bilAdjoint D f x)) = f (C.bilAdjoint D f (q x))
  rw [m.adjoint,m.fixed]

omit [FiniteDimensional ℂ V] in
theorem deleted_stable : Preserves (ad q) (deleted D f) := by
  intro a ha
  rw [mem_deleted]
  refine ⟨D.lie_mem_k m.right ha.1,fun x ↦ ?_⟩
  change q (a (f x)) - a (q (f x)) = 0
  rw [m.fixed,(mem_deleted.mp ha).2,(mem_deleted.mp ha).2,map_zero,sub_zero]

end Joint

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem deleted_joint (C : ClassicalSpace V) (hq : q ∈ deleted D f) : Joint C D f 0 q :=
  ⟨C.k.zero_mem,hq.1,fun x ↦ by rw [(mem_deleted.mp hq).2,LinearMap.zero_apply,map_zero]⟩

theorem joint_lift (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hp : p ∈ central C (C.momentLeft D f)) :
    ∃ q, Joint C D f p q := by
  have hc (x : V) : p (C.momentLeft D f x) = C.momentLeft D f (p x) :=
    DFunLike.congr_fun (mem_central.mp hp).2.eq x
  have h0 : ker f ≤ ker (f ∘ₗ p) := by
    intro x hx
    change p x ∈ ker f
    rw [hk,mem_ker,← hc,mem_ker.mp (hk ▸ hx : x ∈ ker (C.momentLeft D f)),map_zero]
  have hs (x y : V) : D.B ((f ∘ₗ p) x) (f y) + D.B (f x) ((f ∘ₗ p) y) = 0 := by
    rw [comp_apply,comp_apply,← C.bilAdjoint_spec D f,← C.bilAdjoint_spec D f]
    change C.B (p x) (C.momentLeft D f y) + C.B x (C.momentLeft D f (p y)) = 0
    rw [← hc]
    exact hp.1.1 _ _
  obtain ⟨q,hq,h⟩ := extend h0 hs
  have hz : (0 : V →ₗ[ℂ] W) = variation f p q := by
    ext x
    exact (sub_eq_zero.mpr (h x)).symm
  have hh := compact_variation hd hf (Submodule.zero_mem _) hz
  have ht : C.compactPart p = p := by
    rw [compactPart,(C.mem_k.mp hp.1).2,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  rw [ht] at hh
  exact ⟨_,hp.1,D.compactPart_mem hq,fun x ↦ sub_eq_zero.mp (LinearMap.congr_fun hh.symm x)⟩

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
