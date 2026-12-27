import CombUnipotent.Unitary.RealTrace

/-! # The tensor and Hom actions are equivariantly identified -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace HomModel
open scoped TensorProduct
open Moment

variable (R) (b : RealBasis R)

def linear : V ⊗[ℂ] W →ₗ[ℂ] (W →ₗ[ℂ] V) where
  toFun := arrow R b
  map_add' _ _ := by ext; simp [arrow]
  map_smul' _ _ := by ext; simp [arrow]

theorem onto [FiniteDimensional ℂ W] (h : Isometry.Regular R) :
    Function.Surjective (linear (V := V) R b) := by
  have Y : Adjoint R 0 := ⟨h,by simp⟩
  intro f
  obtain ⟨z,hz⟩ := tensor_preimage R Y (f.comp b.j)
  refine ⟨z,?_⟩
  ext y
  change left R z (b.j y) = f y
  rw [hz,comp_apply,b.twice]

theorem bijective [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (h : Isometry.Regular R) :
    Function.Bijective (linear (V := V) R b) := by
  have he : finrank ℂ (V ⊗[ℂ] W) = finrank ℂ (W →ₗ[ℂ] V) := by
    rw [finrank_tensorProduct,finrank_linearMap,Nat.mul_comm]
  exact ⟨(injective_iff_surjective_of_finrank_eq_finrank he).mpr (onto R b h),onto R b h⟩

def twistEquiv (e : W ≃ₗ[ℂ] W) : W ≃ₗ[ℂ] W where
  toLinearMap := twist R b e.toLinearMap
  invFun := twist R b e.symm.toLinearMap
  left_inv := by intro v; simp [twist,b.twice]
  right_inv := by intro v; simp [twist,b.twice]

theorem twist_unitary {f : W ≃ₗ[ℂ] W} (h : Isometry.Preserves R R f) :
    Isometry.Preserves R R (twistEquiv R b f) := by
  intro x y
  change R.B (b.j (f (b.j x))) (b.j (f (b.j y))) = _
  rw [b.anti,h,b.anti,starRingEnd_self_apply]

theorem equivariant (e : V ≃ₗ[ℂ] V) {f : W ≃ₗ[ℂ] W} (h : Isometry.Preserves R R f)
    (z : V ⊗[ℂ] W) (y : W) :
    arrow R b (TensorProduct.map e.toLinearMap f.toLinearMap z) y =
      e (arrow R b z ((twistEquiv R b f).symm y)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x w =>
    have hh : R.B (f w) (b.j y) = R.B w (f.symm (b.j y)) := by
      rw [← h w (f.symm _),f.apply_symm_apply]
    rw [TensorProduct.map_tmul]
    change left R (e x ⊗ₜ[ℂ] f w) (b.j y) =
      e (left R (x ⊗ₜ[ℂ] w) (b.j (b.j (f.symm (b.j y)))))
    rw [left_pure,left_pure,b.twice,hh,map_smul]
  | add a c ha hc =>
    change linear R b _ _ = e (linear R b _ _)
    simp only [map_add,LinearMap.add_apply]
    rw [show linear R b (TensorProduct.map e.toLinearMap f.toLinearMap a) y = _ from ha,
      show linear R b (TensorProduct.map e.toLinearMap f.toLinearMap c) y = _ from hc]
    rfl

end HomModel

end BMSZ.TypeA.Induction
