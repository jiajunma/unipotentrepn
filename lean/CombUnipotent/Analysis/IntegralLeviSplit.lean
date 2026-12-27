import CombUnipotent.Analysis.IntegralLeviKernel

/-! # Split Levi decomposition of the actual centralizer in the complex compact group -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}


omit [FiniteDimensional ℂ V]

def isotropy (C : ClassicalSpace V) (x : Module.End ℂ V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | g ∈ C.complexK ∧ Central C x g}
  one_mem' := ⟨C.complexK.one_mem,⟨fun _ ↦ rfl,fun _ ↦ rfl⟩⟩
  mul_mem' ha hb := ⟨C.complexK.mul_mem ha.1 hb.1,⟨fun v ↦ by
    rw [mul_apply_eq_comp,ha.2.grade,hb.2.grade,mul_apply_eq_comp],fun v ↦ by
    rw [mul_apply_eq_comp,ha.2.commute,hb.2.commute,mul_apply_eq_comp]⟩⟩
  inv_mem' ha := ⟨C.complexK.inv_mem ha.1,⟨inverse_commute _ ha.2.grade,
    inverse_commute _ ha.2.commute⟩⟩

namespace Frame
variable (H : Frame A)

def retract : isotropy C H.X →* Parts A where
  toFun g := H.proj g.prop.1 g.prop.2
  map_one' := by
    funext i
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    exact H.include_entry i v
  map_mul' g f := proj_mul g.prop.1 g.prop.2 f.prop.1 f.prop.2
    (show Central C H.X (g*f).val from (g*f).prop.2)

def insert : Parts A →* isotropy C H.X where
  toFun r := ⟨H.block r,H.block_in r,H.block_central r⟩
  map_one' := Subtype.ext H.block_one
  map_mul' r q := Subtype.ext (H.block_mul r q)

theorem retract_insert (r : Parts A) : H.retract (H.insert r) = r := H.proj_block r

theorem unipotent (g : isotropy C H.X) (h : H.retract g = 1) :
    (g.val.toLinearMap - 1)^(l*l) = 0 := by
  let N : Module.End ℂ V := g.val.toLinearMap - 1
  have u : Central C H.X g.val := g.prop.2
  have hc (x : V) : H.X (N x) = N (H.X x) := by
    change H.X (g.val x - x) = g.val (H.X x) - H.X x
    rw [map_sub,u.commute]
  have ht (m : ℕ) (v : V) (hv : (H.X^m) v = 0) : (N^(l*m)) v = 0 := by
    induction m generalizing v with
    | zero => rw [pow_zero,one_apply_eq_self] at hv;rw [hv,map_zero]
    | succ m ih =>
      rw [pow_succ,mul_apply_eq_comp] at hv
      rw [Nat.mul_succ,add_comm,pow_add,mul_apply_eq_comp]
      apply H.radical_kills g.prop.1 u h
      rw [← HalfFlag.intertwine_pow (f := H.X) (fun z ↦ (hc z).symm)]
      exact ih _ hv
  exact LinearMap.ext fun v ↦ ht l v (by rw [H.power,LinearMap.zero_apply])

theorem decomposition (g : isotropy C H.X) :
    ∃ z : isotropy C H.X, H.retract z = 1 ∧ (z.val.toLinearMap - 1)^(l*l) = 0 ∧
      g = H.insert (H.retract g) * z := by
  let z := (H.insert (H.retract g))⁻¹ * g
  have h : H.retract z = 1 := by unfold z; rw [map_mul,map_inv,H.retract_insert,inv_mul_cancel]
  exact ⟨z,h,H.unipotent z h,(mul_inv_cancel_left _ _).symm⟩

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
