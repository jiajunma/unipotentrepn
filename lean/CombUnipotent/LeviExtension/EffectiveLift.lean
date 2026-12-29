import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Extension of a multiplicative linear inclusion to the coefficient ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {S X Y : Type} [CommRing S] [Algebra ℂ S] [Ring X] [Algebra ℂ X]
  [Ring Y] [Algebra ℂ Y] (j : X →ₗ[ℂ] Y)

theorem lift_mul (hj : ∀ x y, j (x*y) = j x * j y) (u v : S ⊗[ℂ] X) :
    j.lTensor S (u * v) = j.lTensor S u * j.lTensor S v := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.lTensor_tmul,hj,
        LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | add _ _ hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]

theorem lift_power (hj : ∀ x y, j (x*y) = j x * j y) (u : S ⊗[ℂ] X) {n : ℕ}
    (hn : 0 < n) : j.lTensor S (u ^ n) = j.lTensor S u ^ n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,lift_mul j hj,ih (Nat.succ_pos _),pow_succ _ (r+1)]

theorem lift_left (a : Y) (h : ∀ x, a * j x = 0) (u : S ⊗[ℂ] X) :
    ((1 : S) ⊗ₜ[ℂ] a) * j.lTensor S u = 0 := by
  induction u with
  | tmul => rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul,h,TensorProduct.tmul_zero]
  | add _ _ hx hy => rw [map_add,mul_add,hx,hy,add_zero]

theorem lift_right (a : Y) (h : ∀ x, j x * a = 0) (u : S ⊗[ℂ] X) :
    j.lTensor S u * ((1 : S) ⊗ₜ[ℂ] a) = 0 := by
  induction u with
  | tmul => rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul,h,TensorProduct.tmul_zero]
  | add _ _ hx hy => rw [map_add,add_mul,hx,hy,add_zero]

end BMSZ.Theory.LeviExtension.Effective
