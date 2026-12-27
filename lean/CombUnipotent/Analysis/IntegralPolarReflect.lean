import CombUnipotent.Analysis.IntegralPolarTransitive

/-! # An explicit local isometry between nondegenerate joint images -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

namespace Reflect

variable [FiniteDimensional ℂ V] {u : Module.End ℂ V}

def adj (A : Module.End ℂ V) : Module.End ℂ V :=
  let e := toMatrixAlgEquiv (Module.finBasis ℂ V)
  e.symm (e A).adjugate

theorem mul_adj (A : Module.End ℂ V) : A * adj A = LinearMap.det A • (1 : Module.End ℂ V) := by
  let b := Module.finBasis ℂ V
  let e := toMatrixAlgEquiv b
  have hh : (e A).det = LinearMap.det A := det_toMatrix b A
  apply e.injective
  change e (A * e.symm (e A).adjugate) = _
  rw [map_mul,e.apply_symm_apply,map_smul,map_one,Matrix.mul_adjugate,hh]

def pivot (C : ClassicalSpace V) (D : ClassicalSpace W) (u : Module.End ℂ V)
    (f g : V →ₗ[ℂ] W) : Module.End ℂ V :=
  1 + u.comp ((C.bilAdjoint D g).comp f)

def numerator (C : ClassicalSpace V) (D : ClassicalSpace W) (u : Module.End ℂ V)
    (f g : V →ₗ[ℂ] W) : Module.End ℂ W :=
  (f+g).comp ((adj (pivot C D u f g)).comp (u.comp (C.bilAdjoint D (f+g)))) -
    LinearMap.det (pivot C D u f g) • 1

def reflect (C : ClassicalSpace V) (D : ClassicalSpace W) (u : Module.End ℂ V)
    (f g : V →ₗ[ℂ] W) : Module.End ℂ W :=
  (LinearMap.det (pivot C D u f g))⁻¹ • numerator C D u f g

def Split (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W)
    (u : Module.End ℂ V) : Prop :=
  ∀ v, C.momentLeft D f (u (C.momentLeft D f v)) = C.momentLeft D f v

theorem center (hu : Split C D f u) : LinearMap.det (pivot C D u f f) ≠ 0 := by
  apply mt det_eq_zero_iff_ker_ne_bot.mp
  apply not_not.mpr
  rw [LinearMap.ker_eq_bot]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change x + u (C.momentLeft D f x) = 0 at hx
  have he := congrArg (C.momentLeft D f) hx
  rw [map_add,hu x,map_zero,← two_smul ℂ] at he
  rwa [(smul_eq_zero.mp he).resolve_left two_ne_zero,map_zero,add_zero] at hx

structure Valid (C : ClassicalSpace V) (D : ClassicalSpace W) (u : Module.End ℂ V)
    (f g : V →ₗ[ℂ] W) : Prop where
  split : Split C D f u
  left : ker f = ker (C.momentLeft D f)
  right : ker g = ker (C.momentLeft D g)
  same : C.momentLeft D f = C.momentLeft D g
  good : LinearMap.det (pivot C D u f g) ≠ 0

namespace Valid
variable (h : Valid C D u f g)

include h in
theorem project (w : W) :
    C.momentLeft D f (u (C.bilAdjoint D (f+g) w)) = C.bilAdjoint D (f+g) w := by
  obtain ⟨x,hx⟩ := C.exists_range_projection D f h.left w
  obtain ⟨y,hy⟩ := C.exists_range_projection D g h.right w
  have he : C.bilAdjoint D (f+g) w = C.momentLeft D f (x+y) := by
    rw [map_add,LinearMap.add_apply,← hx,← hy,map_add (C.momentLeft D f),
      show C.bilAdjoint D g (g y) = C.momentLeft D f y from DFunLike.congr_fun h.same.symm y]
    rfl
  rw [he,h.split]

include h in
theorem equation (x : V) : C.momentLeft D f (pivot C D u f g x) = C.bilAdjoint D (f+g) (f x) := by
  obtain ⟨y,hy⟩ := C.exists_range_projection D g h.right (f x)
  have he : C.bilAdjoint D g (f x) = C.momentLeft D f y :=
    hy.symm.trans (DFunLike.congr_fun h.same.symm y)
  change C.momentLeft D f (x + u (C.bilAdjoint D g (f x))) = _
  rw [map_add,map_add,LinearMap.add_apply,he,h.split]
  rfl

include h in
theorem unique {x : V} (hx : C.bilAdjoint D (f+g) (f x) = 0) : (f+g) x = 0 := by
  rw [← h.equation] at hx
  let A := pivot C D u f g
  have hz : f (A x) = 0 := mem_ker.mp (h.left.ge (mem_ker.mpr hx))
  have hv : A (A x) = A x := by
    change A x + u (C.bilAdjoint D g (f (A x))) = _
    rw [hz,map_zero,map_zero,add_zero]
  have hh : A x = x := (equivOfDetNeZero _ h.good).injective hv
  change C.momentLeft D f (A x) = 0 at hx
  rw [hh] at hx hz
  have hw : g x = 0 :=
    mem_ker.mp (h.right.ge (mem_ker.mpr ((DFunLike.congr_fun h.same.symm x).trans hx)))
  rw [LinearMap.add_apply,hz,hw,add_zero]

end Valid
end Reflect

end BMSZ.ClassicalSpace.PolarOrbit
