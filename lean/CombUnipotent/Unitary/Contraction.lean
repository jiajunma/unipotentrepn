import CombUnipotent.Unitary.Moment

/-! # The contractions and product form of the ordinary Hermitian tensor on page 91 -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

open scoped TensorProduct
namespace Moment
variable (Q R)

def pure (v : V) (w : W) : W →ₗ⋆[ℂ] V where
  toFun y := R.B w y • v
  map_add' y t := by rw [R.add_right,add_smul]
  map_smul' c y := by rw [R.smul_right,mul_smul]

@[simp] theorem pure_apply (v : V) (w y : W) : pure R v w y = R.B w y • v := rfl

def left : V ⊗[ℂ] W →ₗ[ℂ] (W →ₗ⋆[ℂ] V) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (pure R)
    (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun _ _ _ ↦ by ext; simp only [pure_apply,LinearMap.smul_apply]; apply smul_comm)
    (fun _ _ _ ↦ by ext; simp [R.add,add_smul])
    (fun _ _ _ ↦ by ext; simp [R.smul,mul_smul]))

@[simp] theorem left_pure (v : V) (w y : W) :
    left R (v ⊗ₜ[ℂ] w) y = R.B w y • v := by
  rw [left,TensorProduct.lift.tmul]
  rfl

def right : V ⊗[ℂ] W →ₗ[ℂ] (V →ₗ⋆[ℂ] W) :=
  (left Q).comp (TensorProduct.comm ℂ V W).toLinearMap

@[simp] theorem right_pure (v x : V) (w : W) :
    right Q (v ⊗ₜ[ℂ] w) x = Q.B v x • w := by simp [right]

theorem transpose (z : V ⊗[ℂ] W) (x y) :
    Q.B (left R z y) x = R.B (right Q z x) y := by
  induction z using TensorProduct.inductionOn with
  | tmul v w => simp [Q.smul,R.smul,mul_comm]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,Q.add,R.add,ha,hb]

def top (z : V ⊗[ℂ] W) : Module.End ℂ V := (left R z).comp (right Q z)
def bottom (z : V ⊗[ℂ] W) : Module.End ℂ W := (right Q z).comp (left R z)

theorem moments (z : V ⊗[ℂ] W) :
    Moment Q R (left R z) (right Q z) (top Q R z) (bottom Q R z) :=
  ⟨transpose Q R z,fun _ ↦ rfl,fun _ ↦ rfl⟩

def evaluate (t : V ⊗[ℂ] W) : V ⊗[ℂ] W →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w ↦ Q.B v (left R t w))
    (fun _ _ _ ↦ Q.add _ _ _) (fun _ _ _ ↦ Q.smul _ _ _)
    (fun _ _ _ ↦ by rw [map_add,Q.add_right])
    (fun _ _ _ ↦ by simp [Q.smul_right]))

@[simp] theorem evaluate_pure (t : V ⊗[ℂ] W) (v w) :
    evaluate Q R t (v ⊗ₜ[ℂ] w) = Q.B v (left R t w) := by
  rw [evaluate,TensorProduct.lift.tmul]
  rfl

theorem evaluate_herm (s t : V ⊗[ℂ] W) :
    conj (evaluate Q R t s) = evaluate Q R s t := by
  induction s using TensorProduct.inductionOn with
  | tmul v w =>
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [Q.smul_right,Q.herm,R.herm]
    | add a b ha hb =>
      simp only [evaluate_pure,map_add,LinearMap.add_apply,Q.add_right] at *
      rw [ha,hb]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb]
    clear ha hb
    induction t using TensorProduct.inductionOn with
    | tmul v w => simp [Q.add_right]
    | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]

def product : Hermitian (V ⊗[ℂ] W) where
  B s t := evaluate Q R t s
  add _ _ _ := map_add _ _ _
  smul c x y := map_smul (evaluate Q R y) c x
  herm := evaluate_herm Q R

theorem product_pure (v x : V) (w y : W) :
    (product Q R).B (v ⊗ₜ[ℂ] w) (x ⊗ₜ[ℂ] y) = Q.B v x * R.B w y := by
  simp [product,Q.smul_right,R.herm,mul_comm]

end Moment

end BMSZ.TypeA.Induction
