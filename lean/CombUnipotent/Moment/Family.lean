import CombUnipotent.Moment.Comparison

/-! # The graded and real string realizations with the same multiplicity spaces -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open BMSZ.Orbit.OrthogonalFamily

variable {C : ClassicalSpace V} {l : ℕ} (A : StringFamily C l)

def combined : OrthogonalFamily C A.row :=
  ⟨fun i ↦ model (A.M i).space i.val,A.sign,A.dot⟩

theorem component (x : A.module) (i : Fin l) :
    (combined A).space.S x i = (model (A.M i).space i.val).S (x i) := by
  let D := model (A.M i).space i.val
  change (phase C.d)⁻¹ • D.L (x i) = (phase D.d)⁻¹ • D.L (x i)
  rw [show D.d = C.d from A.dot i]

theorem odd : A.X ∈ (combined A).space.p := by
  refine ⟨A.element.skew,fun x ↦ ?_⟩
  funext i
  rw [component,Pi.neg_apply]
  change (model (A.M i).space i.val).S (shift i.val (x i)) =
    -shift i.val ((combined A).space.S x i)
  rw [component]
  exact (shift_odd _ _).2 _

def topMap (i : Fin l) : (A.M i).V →ₗ[ℂ] A.module :=
  (LinearMap.single ℂ A.row i) ∘ₗ slot 0

theorem end_of_string (i : Fin l) (x : (A.M i).V) :
    topMap A i x ∈ Orbit.level A.X i.val := by
  refine ⟨?_,A.bottom i x,?_⟩
  · change A.X (topMap A i x) = 0
    rw [StringFamily.X,topMap,comp_apply,LinearMap.single_apply,sum_single,
      StringSpace.first,Pi.single_zero]
  · rw [StringFamily.X,StringFamily.bottom,comp_apply,LinearMap.single_apply,pow_single,
      StringSpace.ends]
    rfl

theorem no_room {n k : ℕ} (x : Fin (n+1) → V) (j : Fin (n+1))
    (h : n < j.val + k) : (shift n ^ k) x j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    cases j using Fin.lastCases with
    | last => exact StringSpace.last _
    | cast j =>
      rw [StringSpace.cast]
      apply ih
      simp only [Fin.val_succ,Fin.val_castSucc] at h ⊢
      omega

theorem independent (i : Fin l) (x : (A.M i).V)
    (hx : topMap A i x ∈ Orbit.level A.X (i.val+1)) : x = 0 := by
  obtain ⟨y,hy⟩ := hx.2
  have hp (n : ℕ) : (A.X ^ n) y i = (shift i.val ^ n) (y i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact congrArg (shift i.val) ih
  have he := congrFun (congrFun hy i) 0
  rw [hp,no_room _ _ (by simp)] at he
  simpa [topMap,slot] using he.symm

end Strings

end BMSZ.Moment
