import CombUnipotent.Analysis.ThetaSpectral
import CombUnipotent.Classical.Weights

/-!
# The compact part of the tensor Casimir

On Hom spaces the defining factor acts contragrediently. Consequently
the mixed term in the positive compact Laplacian has a plus sign.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap BMSZ.ClassicalSpace
open scoped Classical

variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def laplace (a : I → Module.End ℂ V) : Module.End ℂ V :=
  -(∑ i, a i * a i)

def mixed (a : I → Module.End ℂ V) (b : I → Module.End ℂ W) :
    Module.End ℂ (V →ₗ[ℂ] W) := ∑ i, homEnd (a i) (b i)

def diagonal (a : Module.End ℂ V) (b : Module.End ℂ W) :
    Module.End ℂ (V →ₗ[ℂ] W) := homEnd 1 b - homEnd a 1

variable (a : I → Module.End ℂ V) (b : I → Module.End ℂ W)

theorem laplace_apply (x : V) : laplace a x = -(∑ i, a i (a i x)) := by
  simp only [laplace,LinearMap.neg_apply,LinearMap.sum_apply,mul_apply_eq_comp]

theorem mixed_apply (f : V →ₗ[ℂ] W) (x : V) : mixed a b f x = ∑ i, b i (f (a i x)) := by
  simp only [mixed,LinearMap.sum_apply]
  rfl

theorem diagonal_apply (A : Module.End ℂ V) (B : Module.End ℂ W)
    (f : V →ₗ[ℂ] W) (x : V) : diagonal A B f x = B (f x) - f (A x) := rfl

theorem laplace_diagonal (t : ℂ) (f : V →ₗ[ℂ] W) (x : V) :
    laplace (fun i ↦ diagonal (a i) (t • b i)) f x =
      f (laplace a x) + (t*t) • laplace b (f x) + (2*t) • mixed a b f x := by
  simp only [laplace_apply, LinearMap.neg_apply, LinearMap.sum_apply, diagonal_apply, mixed_apply,
    LinearMap.smul_apply, map_sub, map_smul, map_neg, map_sum, smul_neg, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul, mul_smul, two_smul]
  abel

theorem laplace_diagonal_one (f : V →ₗ[ℂ] W) (x : V) :
    laplace (fun i ↦ diagonal (a i) (b i)) f x =
      f (laplace a x) + laplace b (f x) + (2:ℂ) • mixed a b f x := by
  simpa using laplace_diagonal a b 1 f x

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem trace_mixed (h : ∀ i, trace ℂ V (a i) = 0) :
    trace ℂ _ (mixed a b) = 0 := by
  simp [mixed, trace_homEnd, h]

theorem trace_mixed_square (m : ℝ)
    (ha : ∀ i j, trace ℂ V (a i * a j) = if i = j then -(m:ℂ) else 0) :
    trace ℂ _ (mixed a b * mixed a b) = (m:ℂ) * trace ℂ W (laplace b) := by
  classical
  simp only [mixed,Finset.sum_mul,Finset.mul_sum,map_sum,homEnd_mul,trace_homEnd,ha,
    ite_mul,zero_mul,laplace,map_neg]
  simp [Finset.mul_sum]

theorem mixed_second_moment (m : ℝ)
    (ha : ∀ i j, trace ℂ V (a i * a j) = if i = j then -(m:ℂ) else 0)
    (z : ℂ) (hb : laplace b = z • LinearMap.id) :
    (trace ℂ _ (mixed a b * mixed a b)).re = m * (finrank ℂ W * z.re) := by
  rw [trace_mixed_square a b m ha, hb, map_smul, trace_id, smul_eq_mul, mul_comm z,
    Complex.re_ofReal_mul, Complex.mul_re]
  simp

end BMSZ.Analysis.SectionTen.HarishChandra
