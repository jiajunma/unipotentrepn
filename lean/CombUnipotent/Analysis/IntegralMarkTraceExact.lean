import CombUnipotent.Analysis.IntegralMarkTraceKernel

/-! # The infinitesimal determinant identity (8.14) -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


def action (p : Module.End ℂ V) (q : Module.End ℂ W) :
    Module.End ℂ (V →ₗ[ℂ] W) where
  toFun x := variation x p q
  map_add' x y := by
    ext z
    simp [variation]
    abel
  map_smul' c x := by
    ext z
    simp [variation,smul_sub]

def tangentKernel (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :=
  C.polarization D ⊓ ker (differential C D f)

namespace Joint

variable (m : Joint C D f p q)
include m
omit [FiniteDimensional ℂ W] in
theorem equivariant (b : V →ₗ[ℂ] W) :
    differential C D f (action p q b) = ad q (differential C D f b) := by
  ext y
  change variation b p q (C.bilAdjoint D f y) +
      f (C.bilAdjoint D (variation b p q) y) =
    q (b (C.bilAdjoint D f y) + f (C.bilAdjoint D b y)) -
      (b (C.bilAdjoint D f (q y)) + f (C.bilAdjoint D b (q y)))
  rw [var_adjoint m.left.1 m.right.1,m.adjoint,variation,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,map_sub,map_add,m.fixed]
  abel

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem intertwines (x : Module.End ℂ V × Module.End ℂ W) :
    direction f (((ad p).prodMap (ad q)) x) = action p q (direction f x) := by
  ext v
  change q (x.2 (f v)) - x.2 (q (f v)) - f (p (x.1 v) - x.1 (p v)) =
    q (x.2 (f v) - f (x.1 v)) - (x.2 (f (p v)) - f (x.1 (p v)))
  rw [map_sub,map_sub,m.fixed,m.fixed]
  abel

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem stable (hd : C.IsHoweDual D) : Preserves (action p q) (C.polarization D) :=
  fun _ hb ↦ variation_mem hd hb m.left m.right

omit [FiniteDimensional ℂ W] in
theorem stable_kernel (hd : C.IsHoweDual D) : Preserves (action p q) (tangentKernel C D f) := by
  intro b hb
  exact ⟨m.stable hd _ hb.1,mem_ker.mpr (by rw [m.equivariant,mem_ker.mp hb.2,map_zero])⟩

omit [FiniteDimensional ℂ W] in
theorem stable_image (hd : C.IsHoweDual D) : Preserves (ad q) (tangentImage C D f) := by
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨action p q b,m.stable hd _ hb,m.equivariant b⟩

theorem trace_kernel (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) :
    tr (action p q) (C.polarization D) = tr (action p q) (tangentKernel C D f) := by
  rw [trace_image (m.stable hd) (m.stable_kernel hd) (m.stable_image hd)
    inf_le_left (differential C D f) (fun b hb ↦ ⟨b,hb,rfl⟩) (fun _ h ↦ h)
    (fun x hx ↦ ⟨fun h ↦ ⟨hx,mem_ker.mpr h⟩,fun h ↦ mem_ker.mp h.2⟩)
    (fun x _ ↦ m.equivariant x),
    trace_ad (image_perfect hd hf hk) (m.stable_image hd),add_zero]

theorem lemma_8_22 {xs : DualPart} (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) :
    tr (ad p) (central C (C.momentLeft D f)) + tr (action p q) (C.polarization D) =
      tr (ad q) (central D (C.momentRight D f)) := by
  have hk := full_image hd h hx hy
  rw [m.trace_kernel hd hf hk,← m.trace_joint hd hf hk,← m.trace_pairs]
  symm
  apply trace_image m.pair_stable m.joint_stable (m.stable_kernel hd)
    inf_le_left (direction f)
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain ⟨hv,he⟩ := mem_central.mp hv
    exact ⟨variation_mem hd hf hu hv,mem_ker.mpr
      (derivative_zero ⟨u,hu.1,v,hv.1,he,rfl⟩)⟩
  · intro b hb
    obtain ⟨u,hu,v,hv,he,hb⟩ :=
      (lemma_8_21 hd hf hb.1 hx hy h).mp (mem_ker.mp hb.2)
    exact ⟨(u,v),⟨hu,mem_central.mpr ⟨hv,he⟩⟩,hb.symm⟩
  · exact fun x hx ↦ ⟨fun h ↦ ⟨hx,mem_ker.mpr h⟩,fun h ↦ mem_ker.mp h.2⟩
  · exact fun x _ ↦ m.intertwines x

end Joint

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
