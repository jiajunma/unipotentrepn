import CombUnipotent.Orbit.PrimitiveMatch
import CombUnipotent.Orbit.PrimitiveKernel
import CombUnipotent.Orbit.AdjustForm

/-! # The comparison of forms is unipotent after matching primitive spaces -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap Hermitian ClassicalSpace HalfFlag

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {T : Module.End ℂ V} {U : Module.End ℂ W}
  {h : RealElement C T} {k : RealElement D U} {P : Submodule ℂ V}
  {n m : ℕ} {f : V ≃ₗ[ℂ] W}

theorem RealHead.in_lower (a : RealHead h n P) {x : V} (hx : x ∈ ker (T^(n+1)))
    (hz : ∀ y : P, C.B ((T^n) x) y = 0) : x ∈ lower T n := by
  rw [← primitive_rad h]
  refine ⟨hx,?_⟩
  rw [← a.cover,Hermitian.perp_sup]
  constructor
  · intro y hy
    rw [← primitive_rad h] at hy
    exact (h.form n).swap_zero (hy.2 x hx)
  · exact h.in_perp.mpr fun y hy ↦ hz ⟨_,a.stable y hy⟩

namespace RealMatch
variable (A : RealMatch h k)

theorem lower_ratio (hf : ∀ x, U (f x) = f (T x)) (hb : ∀ i (x : A.H i), f x = A.e i x)
    (i : ℕ) (x : V) (hx : x ∈ A.H i) : (ratio C D f - 1) x ∈ lower T i := by
  have hc := ratio_commute h.skew k.skew hf
  apply (A.source i).in_lower
  · exact stable_kernel (N := ratio C D f - 1) (fun x ↦ by
      rw [LinearMap.sub_apply,LinearMap.sub_apply,one_apply_eq_self,
        one_apply_eq_self,map_sub,hc]) ((A.left i).le hx)
  · let u : A.H i := ⟨x,hx⟩
    intro y
    change C.B ((T^i) ((ratio C D f - 1) u.val)) y.val = 0
    rw [LinearMap.sub_apply,one_apply_eq_self,map_sub,
      intertwine_pow (f := ratio C D f) hc,map_sub,LinearMap.sub_apply,
      ratio_apply]
    have hpow : (U^i) (f u) = f ((T^i) u.val) := intertwine_pow (f := f.toLinearMap) hf i u
    rw [← hpow]
    change D.B ((U^i) (f u)) (f y) - _ = 0
    rw [hb,hb,A.primitive,sub_self]

theorem unipotent (ht : T^m = 0) (hf : ∀ x, U (f x) = f (T x))
    (hb : ∀ i (x : A.H i), f x = A.e i x) : IsNilpotent (ratio C D f - 1) := by
  refine ⟨m*m,nilpotent_kernel A.left ht ?_ (A.lower_ratio hf hb)⟩
  intro x
  rw [LinearMap.sub_apply,LinearMap.sub_apply,one_apply_eq_self,one_apply_eq_self,
    map_sub,ratio_commute h.skew k.skew hf]

end RealMatch
end BMSZ.Orbit.Jordan
