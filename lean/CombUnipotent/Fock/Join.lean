import CombUnipotent.Fock.Vanishing

/-! # Diagonal torus weights on the product of the two Fock models -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

def left (x : Degrees (I ⊕ K)) : Degrees I := x ∘ Sum.inl
def right (x : Degrees (I ⊕ K)) : Degrees K := x ∘ Sum.inr

theorem weights (k : ℕ × ℕ → ℕ) (x : Degrees (I ⊕ K)) (u : Degrees J) :
    weight k x u = weight k (left x) u + weight k (right x) (0 : Degrees Empty) := by
  simp [weight,left,right,Fintype.sum_sum_type]
  ring

/-- Join the positive copies. The second oscillator has no negative copy. -/
def join (f : Poly I J →ₗ[ℂ] Poly K Empty →ₗ[ℂ] V) :
    Poly (I ⊕ K) J →ₗ[ℂ] V :=
  onMonomials fun x u ↦ f (mon (left x) u) (mon (right x) 0)

omit [Fintype I] [Fintype J] [Fintype K] in
@[simp] theorem join_mon (f : Poly I J →ₗ[ℂ] Poly K Empty →ₗ[ℂ] V) (x u) :
    join f (mon x u) = f (mon (left x) u) (mon (right x) 0) := on_mon _ _ _

omit [Fintype I] [Fintype J] [Fintype K] in
theorem join_zero {f : Poly I J →ₗ[ℂ] Poly K Empty →ₗ[ℂ] V}
    (h : join f = 0) : f = 0 := by
  refine ext_mon fun x u ↦ ext_mon fun y v ↦ ?_
  have hz : v = 0 := Subsingleton.elim _ _
  subst v
  have hl : left (Sum.elim x y) = x := by funext i; rfl
  have hr : right (Sum.elim x y) = y := by funext i; rfl
  simpa only [join_mon,hl,hr,LinearMap.zero_apply] using DFunLike.congr_fun h (mon (Sum.elim x y) u)

def Diagonal (f : Poly I J →ₗ[ℂ] Poly K Empty →ₗ[ℂ] V)
    (A : Module.End ℂ (Poly I J)) (B : Module.End ℂ (Poly K Empty)) : Prop :=
  ∀ x y, f (A x) y + f x (B y) = 0

theorem join_torus (f : Poly I J →ₗ[ℂ] Poly K Empty →ₗ[ℂ] V) (k : ℕ × ℕ → ℕ)
    (h : Diagonal f (torus k) (torus k)) (p : Poly (I ⊕ K) J) :
    join f (torus k p) = 0 := by
  suffices join f ∘ₗ torus k = 0 from DFunLike.congr_fun this p
  refine ext_mon fun x u ↦ ?_
  have ht := h (mon (left x) u) (mon (right x) 0)
  simp only [torus,on_mon,map_smul,LinearMap.smul_apply] at ht
  simp only [comp_apply,torus,on_mon,map_add,map_smul,join_mon,weights,add_smul,ht,LinearMap.zero_apply]

end BMSZ.UnitaryFock
