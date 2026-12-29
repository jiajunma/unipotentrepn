import CombUnipotent.Annihilator.Adjoint
import CombUnipotent.Annihilator.Coherent
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of a finite-dimensional action along a root reflection

Three quadratic paths on the Cartan generators suffice. The given finite
representation may have a nondiagonal central action.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module Polynomial
open scoped Classical

variable {A : Type} [Ring A] [Algebra ℂ A]

theorem AdPath.trace {x u v : A} (p : AdPath x u v) (t : A →ₗ[ℂ] ℂ)
    (h : ∀ a b, t (a*b) = t (b*a)) : t v = t u := by
  obtain ⟨f,rfl,rfl,hf⟩ := p
  have hz (n : ℕ) : t (f.coeff (n+1)) = 0 := by
    have he := congrArg t ((AdPath.recurrence x f).mp hf n)
    rw [map_smul,map_sub,h,sub_self,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast n.succ_ne_zero)
  rw [eval_eq_sum,Polynomial.sum,map_sum,Finset.sum_eq_single 0]
  · simp
  · rintro (_|n) _ hne
    · exact (hne rfl).elim
    simpa using hz n
  · intro h0
    rw [notMem_support_iff.mp h0,zero_mul,map_zero]

theorem AdSteps.trace {xs : List A} {u v : A} (p : AdSteps xs u v) (M : Fibre A) :
    LinearMap.trace ℂ M.V (M.d v) = LinearMap.trace ℂ M.V (M.d u) := by
  induction xs generalizing v with
  | nil => rw [show u = v from p]
  | cons x l ih =>
    obtain ⟨w,h,g⟩ := p
    refine Eq.trans ?_ (ih h)
    exact g.trace ((LinearMap.trace ℂ M.V).comp M.d.toLinearMap)
      (fun a b ↦ by simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
                    exact LinearMap.trace_mul_comm _ _ _)

variable {D : LieData} {B : Flag D} {R : B.Roots}

theorem LieData.quadratic (D : LieData) (x a b c z : D.L) (ha : ⁅x,a⁆ = b)
    (hb : ⁅x,b⁆ = (2 : ℂ) • c) (hc : ⁅x,c⁆ = 0) (hz : a+b+c = z) :
    AdPath (D.gen x) (D.gen a) (D.gen z) := by
  let p : D.U[X] := C (D.gen a) + C (D.gen b) * X + C (D.gen c) * X^2
  refine ⟨p,by simp [p],
    by simp [p,← hz],(AdPath.recurrence _ _).mpr ?_⟩
  have hx (y) : D.gen x * D.gen y - D.gen y * D.gen x = D.gen ⁅x,y⁆ :=
    (D.bracket_gen x y).symm
  rintro (_|_|_|n)
  · simp [p,hx,ha]
  · norm_num [p,coeff_C_mul_X_pow,coeff_C_mul_X,hx,hb]
  · norm_num [p,coeff_C_mul_X_pow,coeff_C_mul_X,hx,hc]
  · simp [p]

namespace Flag.Roots

def dualReflect (R : B.Roots) (α : R.positive) (H : B.h) :=
  H - α.val H • R.coroot α.val

theorem dual_eval (R : B.Roots) (α : R.positive) (H : B.h) (μ : B.Weight) :
    R.reflect α μ H = μ (R.dualReflect α H) := by
  simp [reflect_apply,dualReflect,mul_comm]

/-- The three factors are exp(e), exp(-f), exp(e) on Cartan generators. -/
theorem reflection_paths (R : B.Roots) (α : R.positive) :
    ∃ l : List D.U, ∀ H : B.h, AdSteps l (D.gen H.val) (D.gen (R.dualReflect α H).val) := by
  obtain ⟨e,f,he,hf,hef⟩ := R.root_pair α.val α.prop
  let h := (R.coroot α.val).val
  have h1 : ⁅h,e⁆ = (2 : ℂ) • e := by rw [he.2 _,R.pair _ α.prop]
  have h2 : ⁅h,f⁆ = -(2 : ℂ) • f := by rw [hf.2 _,LinearMap.neg_apply,R.pair _ α.prop]
  refine ⟨[D.gen e,D.gen (-f),D.gen e],fun H ↦ ?_⟩
  let a := α.val H
  let X := H.val - a • e
  let Y := X - a • h
  have p1 : AdPath (D.gen e) (D.gen H.val) (D.gen X) := by
    apply D.quadratic e _ (-(a • e)) 0
    · rw [← lie_skew,he.2]
    · simp
    · simp
    · simp [X,sub_eq_add_neg]
  have p2 : AdPath (D.gen (-f)) (D.gen X) (D.gen Y) := by
    apply D.quadratic (-f) _ (-(a • f) - a • h) (a • f)
    · unfold X
      rw [neg_lie,lie_sub,lie_smul,← lie_skew f H.val,← lie_skew f e,hef,
        hf.2,LinearMap.neg_apply,neg_smul,neg_neg,smul_neg]
      unfold a h
      abel
    · rw [neg_lie,lie_sub,lie_neg,lie_smul,lie_smul,lie_self,smul_zero,neg_zero,
        ← lie_skew f h,h2]
      module
    · simp
    · unfold Y
      abel
  have p3 : AdPath (D.gen e) (D.gen Y) (D.gen (R.dualReflect α H).val) := by
    apply D.quadratic e _ (a • e) 0
    · unfold Y X
      rw [lie_sub,lie_sub,lie_smul,lie_smul,lie_self,smul_zero,
        ← lie_skew e H.val,he.2,← lie_skew e h,h1]
      unfold a
      module
    · simp
    · simp
    · change Y + _ + _ = H.val - a • h
      unfold Y X
      abel
  exact ⟨_,⟨_,⟨_,rfl,p1⟩,p2⟩,p3⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
