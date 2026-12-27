import CombUnipotent.Analysis.IntegralTangentKernel

/-! # The missing directions in (8.12), including the skew centralizer condition -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

omit [FiniteDimensional ℂ W] in
theorem right_skew (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) : C.momentRight D f ∈ D.g := by
  intro x y
  change D.B (f (C.bilAdjoint D f x)) y + D.B x (f (C.bilAdjoint D f y)) = 0
  rw [← bilAdjoint_spec,bilAdjoint_spec_left C D hd,neg_add_cancel]

variable {r e : Module.End ℂ W}

theorem skew_part (D : ClassicalSpace W) (r : Module.End ℂ W) : r - D.bilAdjoint D r ∈ D.g := by
  intro x y
  simp only [LinearMap.sub_apply,map_sub,move,bilAdjoint_spec]
  ring

theorem commute_skew (he : e ∈ D.g) (hr : ∀ x, r (e x) = 0) (hs : ∀ x, e (r x) = 0) :
    Commute (r - D.bilAdjoint D r) e := by
  show _ * _ = _ * _
  ext y
  apply D.form_ext_right
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.sub_apply,
    hr,map_sub e,hs,map_sub,map_sub,map_zero,bilAdjoint_spec]
  have h₁ := he (r x) y
  have h₂ := he x (D.bilAdjoint D r y)
  rw [hs,LinearMap.map_zero,LinearMap.zero_apply,zero_add] at h₁
  rw [bilAdjoint_spec,hr,LinearMap.map_zero,LinearMap.zero_apply,zero_add] at h₂
  rw [h₁,h₂]

omit [FiniteDimensional ℂ W] in
theorem correction (h : derivative C D f b = 0)
    (hk : ker f = ker (C.momentLeft D f)) (hs : ker f ≤ range (C.momentLeft D f)) :
    ∃ r : Module.End ℂ W, (∀ x, r (f x) = 0) ∧ (∀ y, r y ∈ range f) ∧
      (∀ y, C.momentRight D f (r y) = 0) ∧
      (∀ y, C.bilAdjoint D f y = 0 → C.bilAdjoint D f (r y) = -C.bilAdjoint D b y) := by
  let K := ker (C.bilAdjoint D f)
  have hc := (C.isCompl_range_ker_bilAdjoint D f hk).symm
  let p := K.projection (range f) hc
  let l := -(C.bilAdjoint D b).comp p
  have hl (y : W) : l y ∈ ker f := by
    have hy : C.bilAdjoint D f (p y) = 0 := Submodule.projection_apply_mem hc y
    have he : b (C.bilAdjoint D f (p y)) + f (C.bilAdjoint D b (p y)) = 0 :=
      DFunLike.congr_fun h (p y)
    rw [hy,map_zero,zero_add] at he
    exact mem_ker.mpr (by change f (-(C.bilAdjoint D b (p y))) = 0; rw [map_neg,he,neg_zero])
  obtain ⟨s,hq⟩ := inner_inverse (C.momentLeft D f)
  let r := f.comp (s.comp l)
  have hm (y : W) : C.bilAdjoint D f (r y) = l y := by
    obtain ⟨x,hx⟩ := hs (hl y)
    change C.momentLeft D f (s (l y)) = l y
    rw [← hx,hq]
  refine ⟨r,?_,fun y ↦ ⟨_,rfl⟩,?_,?_⟩
  · intro x
    have hx : p (f x) = 0 := Submodule.projection_apply_right hc (f.rangeRestrict x)
    change f (s (-(C.bilAdjoint D b (p (f x))))) = 0
    rw [hx,map_zero,neg_zero,map_zero,map_zero]
  · intro y
    change f (C.bilAdjoint D f (r y)) = 0
    rw [hm]
    exact mem_ker.mp (hl y)
  · intro y hy
    have hp : p y = y := Submodule.projection_apply_left hc ⟨y,hy⟩
    rw [hm]
    change -C.bilAdjoint D b (p y) = _
    rw [hp]

theorem tangent_extra (hd : C.IsHoweDual D) (h : derivative C D f b = 0)
    (hk : ker f = ker (C.momentLeft D f)) (hs : ker f ≤ range (C.momentLeft D f)) :
    OrbitDirections C.g D.g f (C.momentRight D f) b := by
  obtain ⟨r,hr,hr',he,hq⟩ := correction h hk hs
  refine tangent_of_partner hd h (skew_part D r)
    (commute_skew (right_skew hd f) (fun y ↦ hr _) he) ?_
  intro y hy
  have hz : D.bilAdjoint D r y = 0 := by
    apply D.form_ext_right
    intro x
    obtain ⟨v,hv⟩ := hr' x
    rw [bilAdjoint_spec,← hv,← bilAdjoint_spec C D f,hy,map_zero,map_zero]
  rw [LinearMap.sub_apply,hz,sub_zero,hq y hy,add_neg_cancel]

end BMSZ.ClassicalSpace.MomentTangent
