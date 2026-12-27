import CombUnipotent.Cartans.RealMatrixLieCartan

/-! # Real infinitesimal diagonal families in paired orthogonal coordinates -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {I : Type} {D : FormData I}
  {U : Type} [AddCommGroup U] [Module ℝ U]

structure Diagonal (D : FormData I) (U : Type) [AddCommGroup U] [Module ℝ U] where
  value : U →ₗ[ℝ] Vec I
  inj : Function.Injective value
  skew : ∀ u i, value u (D.partner i) = -value u i
  real : ∀ u i, value u (D.real i) = conj (value u i)
  stable : ∀ u, ∃ v, ∀ i, value v i = -conj (value u i)

namespace Diagonal
variable (F : Diagonal D U)

def op (u : U) : End ℂ (Vec I) where
  toFun := scales (F.value u)
  map_add' x y := by funext i; simp [scales,add_mul]
  map_smul' c x := by funext i; simp [scales,mul_assoc]

theorem apply (u : U) (x : Vec I) (i : I) : F.op u x i = x i * F.value u i := rfl

theorem injective : Function.Injective F.op := by
  intro u v h
  apply F.inj
  funext i
  simpa only [apply,Pi.one_apply,one_mul] using congrFun (DFunLike.congr_fun h (1 : Vec I)) i

variable [Fintype I]

def family : Toral D.space U where
  op := F.op
  add u v := by
    apply LinearMap.ext
    intro x
    funext i
    simp [apply,mul_add]
  smul c u := by
    apply LinearMap.ext
    intro x
    funext i
    simp [apply,Complex.real_smul,mul_left_comm]
  skew u := by
    intro x y
    change D.B (F.op u x) y + D.B x (F.op u y) = 0
    rw [D.B_apply,D.B_apply,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [apply,apply,F.skew]
    ring
  real u := by
    intro x
    funext i
    change D.J (F.op u x) i = F.op u (D.J x) i
    rw [D.J_apply,apply,apply,D.J_apply,F.real,map_mul,Complex.conj_conj,mul_assoc]
  abelian u v := by
    apply LinearMap.ext
    intro x
    funext i
    exact mul_right_comm _ _ _
  stable u := by
    obtain ⟨v,hv⟩ := F.stable u
    refine ⟨v,LinearMap.ext fun x ↦ ?_⟩
    rw [ClassicalSpace.theta_apply,D.space_S]
    funext i
    rw [D.L_apply,apply,apply,hv,D.grade_apply,F.skew,F.real,← mul_assoc]
    exact congrArg (· * -conj (F.value u i)) (congrFun (D.L_sq x) i)
end Diagonal

end BMSZ.Counting.RealMatrix.Regular
