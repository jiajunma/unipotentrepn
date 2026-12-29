import CombUnipotent.Analysis.ThetaTraceTensor
import CombUnipotent.Analysis.CartanLieDimension
import CombUnipotent.AC.Module

/-!
# Infinitesimal invariance of the Cartan trace tensor

Move a bracket from one entry to the other by cyclicity of trace.
The forward and backward contractions use the real axes of the same
trace tensor as in the smooth compact spectral estimate.
-/

noncomputable section
namespace BMSZ.AC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X]
  {Q : ClassicalSpace V} {s : Cover G Q} {R : Signature}

def realInclusion (Q : ClassicalSpace V) : real Q →ₗ[ℝ] Q.g where
  toFun A := ⟨A.val,A.prop.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def realBracket (A B : real Q) : real Q :=
  ⟨A.val * B.val - B.val * A.val,(bracket (realInclusion Q A) (realInclusion Q B)).prop,by
    intro x
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub,A.prop.2 _,B.prop.2 _]⟩

theorem real_trace_transfer (A B D : real Q) :
    tracePair R B (realBracket A D) = -tracePair R D (realBracket A B) := by
  simp only [tracePair,realBracket,mul_sub,map_sub,Complex.sub_re]
  rw [← mul_assoc B.val A.val D.val,trace_mul_comm ℂ (B.val * A.val) D.val,
    ← mul_assoc D.val A.val B.val,trace_mul_comm ℂ (D.val * A.val) B.val]
  ring

variable (A : CartanAxes Q R)

theorem real_brackets {E : Type} [AddCommGroup E] [Module ℝ E]
    (Z : real Q) (F : real Q →ₗ[ℝ] real Q →ₗ[ℝ] E) :
    ∑ i, F (realBracket Z (A.axis i)) (A.dualAxis i) =
      -∑ i, F (A.axis i) (realBracket Z (A.dualAxis i)) := by
  calc
    _ = ∑ i, ∑ j, tracePair R (A.dualAxis j) (realBracket Z (A.axis i)) •
        F (A.axis j) (A.dualAxis i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← A.forward (realBracket Z (A.axis i))]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    _ = _ := by
      rw [Finset.sum_comm,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => rw [← A.backward (realBracket Z (A.dualAxis j))]
      simp only [map_sum,map_smul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_trace_transfer,neg_smul]

/-- Stability for all real directions implies stability for the complex Lie action. -/
theorem HC.of_real (M : HC s X) {U : Submodule ℂ X}
    (h : ∀ A : real Q, ∀ x ∈ U, M.D (realInclusion Q A) x ∈ U) :
    ∀ A : Q.g, ∀ x ∈ U, M.D A x ∈ U := by
  intro A x hx
  let B : real Q := ⟨A.val + Q.sigma A.val,Q.g.add_mem A.prop (Q.sigma_mem_g A.prop),by
    rw [← Q.sigma_eq_iff,sigma_add,Q.sigma_sq,add_comm]⟩
  let C : real Q := ⟨Complex.I • (A.val - Q.sigma A.val),
    Q.g.smul_mem _ (Q.g.sub_mem A.prop (Q.sigma_mem_g A.prop)),by
      rw [← Q.sigma_eq_iff,Q.sigma_smul,sigma_sub,Q.sigma_sq,Complex.conj_I,neg_smul,
        ← smul_neg,neg_sub]⟩
  have he : realInclusion Q B - Complex.I • realInclusion Q C = (2:ℂ) • A := by
    apply Subtype.ext
    change A.val + Q.sigma A.val - Complex.I • Complex.I •
      (A.val - Q.sigma A.val) = (2:ℂ) • A.val
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,two_smul]
    abel
  have hh : M.D ((2:ℂ) • A) x ∈ U := by
    rw [← he,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    exact U.sub_mem (h B x hx) (U.smul_mem _ (h C x hx))
  rw [map_smul,LinearMap.smul_apply] at hh
  exact (U.smul_mem_iff two_ne_zero).mp hh

end BMSZ.AC
