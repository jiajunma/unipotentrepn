import CombUnipotent.Analysis.IntegralTangentExtend

/-! # The kernel condition of (8.6) and skew extension -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

def derivative (C : ClassicalSpace V) (D : ClassicalSpace W) (f b : V →ₗ[ℂ] W) :
    Module.End ℂ W :=
  b.comp (C.bilAdjoint D f) + f.comp (C.bilAdjoint D b)

def variation (f : V →ₗ[ℂ] W) (p : Module.End ℂ V) (q : Module.End ℂ W) :
    V →ₗ[ℂ] W := q.comp f - f.comp p

def OrbitDirections (U : Submodule ℂ (Module.End ℂ V)) (T : Submodule ℂ (Module.End ℂ W))
    (f : V →ₗ[ℂ] W) (e : Module.End ℂ W) (b : V →ₗ[ℂ] W) : Prop :=
  ∃ p ∈ U, ∃ q ∈ T, Commute q e ∧ b = variation f p q

variable {p : Module.End ℂ V} {q : Module.End ℂ W}

omit [FiniteDimensional ℂ W] in
theorem var_adjoint (hp : p ∈ C.g) (hq : q ∈ D.g) (y : W) :
    C.bilAdjoint D (variation f p q) y =
      p (C.bilAdjoint D f y) - C.bilAdjoint D f (q y) := by
  apply C.form_ext_right
  intro x
  rw [bilAdjoint_spec,variation,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_sub,LinearMap.sub_apply,map_sub,bilAdjoint_spec,← bilAdjoint_spec C D f (p x)]
  linear_combination hq (f x) y - hp x (C.bilAdjoint D f y)

omit [FiniteDimensional ℂ W] in
theorem derivative_zero (h : OrbitDirections C.g D.g f (C.momentRight D f) b) :
    derivative C D f b = 0 := by
  obtain ⟨p,hp,q,hq,he,rfl⟩ := h
  ext y
  have hc : q (f (C.bilAdjoint D f y)) = f (C.bilAdjoint D f (q y)) :=
    DFunLike.congr_fun he.eq y
  change (variation f p q) (C.bilAdjoint D f y) + f (C.bilAdjoint D (variation f p q) y) = 0
  rw [var_adjoint hp hq,variation,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_sub,hc]
  abel

omit [FiniteDimensional ℂ W] in
theorem tangent_of_partner (hd : C.IsHoweDual D) (h : derivative C D f b = 0)
    (hq : q ∈ D.g) (hc : Commute q (C.momentRight D f))
    (he : ∀ y, C.bilAdjoint D f y = 0 →
      C.bilAdjoint D b y + C.bilAdjoint D f (q y) = 0) :
    OrbitDirections C.g D.g f (C.momentRight D f) b := by
  let m := C.bilAdjoint D f
  let l := C.bilAdjoint D b + m.comp q
  have hk : ker m ≤ ker l := fun y hy ↦ mem_ker.mpr (he y (mem_ker.mp hy))
  have hs (y z : W) : C.B (l y) (m z) + C.B (m y) (l z) = 0 := by
    have ha : b (m z) + f (C.bilAdjoint D b z) = 0 := DFunLike.congr_fun h z
    have hv : q (f (m z)) = f (m (q z)) := DFunLike.congr_fun hc.eq z
    have hh := congrArg (D.B y) ha
    rw [map_add,map_zero] at hh
    have hw := hq y (f (m z))
    rw [hv] at hw
    rw [show l y = C.bilAdjoint D b y + C.bilAdjoint D f (q y) from rfl,
      show l z = C.bilAdjoint D b z + C.bilAdjoint D f (q z) from rfl,
      map_add,LinearMap.add_apply,map_add,
      bilAdjoint_spec_left C D hd b,bilAdjoint_spec_left C D hd f,
      bilAdjoint_spec_left C D hd f,bilAdjoint_spec_left C D hd f]
    linear_combination -hh - hw
  obtain ⟨p,hp,hl⟩ := extend hk hs
  refine ⟨p,hp,q,hq,hc,?_⟩
  ext x
  apply D.form_ext_right
  intro y
  rw [← neg_inj,← bilAdjoint_spec_left C D hd b,← bilAdjoint_spec_left C D hd (variation f p q),
    var_adjoint hp hq,hl y]
  simp [l,m]

end BMSZ.ClassicalSpace.MomentTangent
