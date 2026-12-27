import CombUnipotent.Analysis.IntegralMarkTraceJoint

/-! # The two trace computations for the joint stabilizer -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem prod_stable (hp : Preserves p U) (hq : Preserves q Z) :
    Preserves (p.prodMap q) (U.prod Z) :=
  fun _ h ↦ ⟨hp _ h.1,hq _ h.2⟩

theorem prod_trace (hp : Preserves p U) (hq : Preserves q Z) :
    tr (p.prodMap q) (U.prod Z) = tr p U + tr q Z := by
  rw [(prod_stable hp hq).trace,hp.trace,hq.trace,← trace_prodMap']
  let u : (U × Z) ≃ₗ[ℂ] U.prod Z :=
    { toFun x := ⟨(x.1.val,x.2.val),x.1.prop,x.2.prop⟩
      invFun x := (⟨x.val.1,x.prop.1⟩,⟨x.val.2,x.prop.2⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← trace_conj' ((restricted hp).prodMap (restricted hq)) u]
  congr 1

theorem bot_prod_trace (p : Module.End ℂ V) (hq : Preserves q Z) :
    tr (p.prodMap q) ((⊥ : Submodule ℂ V).prod Z) = tr q Z := by
  have h : Preserves p ⊥ := by
    intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  have hz : restricted h = 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  rw [prod_trace h hq,h.trace,hz,map_zero,zero_add]

def direction (f : V →ₗ[ℂ] W) :
    (Module.End ℂ V × Module.End ℂ W) →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun x := variation f x.1 x.2
  map_add' x y := by
    ext z
    simp [variation]
    abel
  map_smul' c x := by
    ext z
    simp [variation,smul_sub]

def pair (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :=
  C.k.prod (central D (C.momentRight D f))

def joint (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :=
  pair C D f ⊓ ker (direction f)

omit [FiniteDimensional ℂ W] in
theorem mem_joint {x : Module.End ℂ V × Module.End ℂ W} :
    x ∈ joint C D f ↔ Joint C D f x.1 x.2 := by
  constructor
  · intro hx
    exact ⟨hx.1.1,hx.1.2.1,fun v ↦ sub_eq_zero.mp (LinearMap.congr_fun (mem_ker.mp hx.2) v)⟩
  intro h
  exact ⟨⟨h.left,h.second⟩,mem_ker.mpr (LinearMap.ext fun v ↦ sub_eq_zero.mpr (h.fixed v))⟩

namespace Joint

variable (m : Joint C D f p q)
include m

omit [FiniteDimensional ℂ W] in
theorem pair_stable : Preserves ((ad p).prodMap (ad q)) (pair C D f) :=
  prod_stable (ad_k m.left) (central_ad m.second)

omit [FiniteDimensional ℂ W] in
theorem joint_stable : Preserves ((ad p).prodMap (ad q)) (joint C D f) := by
  intro x hx
  rw [mem_joint] at hx ⊢
  refine ⟨C.lie_mem_k m.left hx.left,D.lie_mem_k m.right hx.right,fun z ↦ ?_⟩
  change q (x.2 (f z)) - x.2 (q (f z)) = f (p (x.1 z) - x.1 (p z))
  rw [hx.fixed,m.fixed,m.fixed,hx.fixed,map_sub]

theorem trace_pairs :
    tr ((ad p).prodMap (ad q)) (pair C D f) =
      tr (ad q) (central D (C.momentRight D f)) := by
  rw [pair,prod_trace (ad_k m.left) (central_ad m.second),trace_compact m.left,zero_add]

theorem trace_joint (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) :
    tr ((ad p).prodMap (ad q)) (joint C D f) =
      tr (ad p) (central C (C.momentLeft D f)) := by
  have h : Preserves (ad p) ⊥ := by
    intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  have hu : (⊥ : Submodule ℂ (Module.End ℂ V)).prod (deleted D f) ≤ joint C D f := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 0 at hx
    rw [hx,mem_joint]
    exact deleted_joint _ hy
  have hq := trace_ad (deleted_perfect hd hf hk) m.deleted_stable
  rw [trace_image m.joint_stable (prod_stable h m.deleted_stable) (central_ad m.first)
      hu (LinearMap.fst ℂ _ _) (fun x hx ↦ (mem_joint.mp hx).first) ?_ ?_ (fun _ _ ↦ rfl),
    bot_prod_trace _ m.deleted_stable,hq,zero_add]
  · intro x hx
    obtain ⟨y,hy⟩ := joint_lift hd hf hk hx
    exact ⟨(x,y),mem_joint.mpr hy,rfl⟩
  · rintro ⟨x,y⟩ hx
    change x = 0 ↔ x = 0 ∧ y ∈ deleted D f
    have hm := mem_joint.mp hx
    refine ⟨fun h ↦ ⟨h,mem_deleted.mpr ⟨hm.right,?_⟩⟩,And.left⟩
    intro z
    exact (hm.fixed z).trans (by simp [h])

end Joint

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
