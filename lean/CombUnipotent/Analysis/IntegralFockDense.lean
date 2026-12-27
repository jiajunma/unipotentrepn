import CombUnipotent.Analysis.IntegralFockPolar
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The real compact group determines holomorphic coefficients of the complexification -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module Analysis.Polar.Conjugacy Filter Topology
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {g : V ≃ₗ[ℂ] V}

structure CompactCurve (C : ClassicalSpace V) (p : ℂ → V ≃ₗ[ℂ] V) : Prop where
  complex : ∀ z, p z ∈ C.complexK
  real : ∀ t : ℝ, p t ∈ C.compactGroup
  diff : ∀ x (φ : Module.Dual ℂ V), Differentiable ℂ fun z ↦ φ (p z x)

variable [FiniteDimensional ℂ V]

namespace PolarPath
variable (hg : g ∈ C.complexK) (D : Spectrum C g.toLinearMap)

theorem unitary (t : ℝ) (x y : V) :
    C.h (g (power D t x)) (g (power D t y)) = C.h x y := by
  have he (i j) : C.h (g (power D t (D.b i))) (g (power D t (D.b j))) =
      C.h (D.b i) (D.b j) := by
    rw [basis,basis,map_smul,map_smul,hsmul,hsmul',← mul_assoc]
    change _ * C.h (g.toLinearMap _) (g.toLinearMap _) = _
    rw [← gram_apply,D.eigen,hsmul,← mul_assoc]
    by_cases h : C.h (D.b i) (D.b j) = 0
    · rw [h,mul_zero]
    have h' := gram_sym C g.toLinearMap (D.b i) (D.b j)
    rw [D.eigen,D.eigen,hsmul,hsmul',Complex.conj_ofReal] at h'
    have hd := Complex.ofReal_injective (mul_right_cancel₀ h h')
    rw [hd,normal t (D.pos j),one_mul]
  have he' (i) (w : V) : C.h (g (power D t (D.b i))) (g (power D t w)) = C.h (D.b i) w := by
    rw [← D.b.sum_repr w]
    unfold ClassicalSpace.h
    simp only [map_sum,map_smul,map_smulₛₗ]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ _ • z) (he i j)
  rw [← D.b.sum_repr x]
  unfold ClassicalSpace.h
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ _ • z) (he' i y)

def path (hg : g ∈ C.complexK) (D : Spectrum C g.toLinearMap)
    (z : ℂ) : V ≃ₗ[ℂ] V :=
  let hi : Function.Injective (power D z) := fun x y h ↦ C.form_ext_right fun w ↦ by
    rw [← isometry hg D z w x,← isometry hg D z w y,h]
  (LinearEquiv.ofBijective (power D z) ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).trans g

theorem path_apply (z : ℂ) (x : V) : path hg D z x = g (power D z x) := rfl

theorem path_end : path hg D (-Complex.I) = g :=
  LinearEquiv.ext fun x ↦ by rw [path_apply,endpoint]

theorem curve : C.CompactCurve (path hg D) := by
  have hc (z : ℂ) : path hg D z ∈ C.complexK := by
    refine ⟨fun x y ↦ ?_,fun x ↦ ?_⟩
    · rw [path_apply,path_apply,hg.1,isometry hg]
    · rw [path_apply,path_apply,hg.2,grade hg]
  refine ⟨hc,fun t ↦ compact_of_unitary (hc _) (unitary D t),?_⟩
  intro x φ
  rw [← D.b.sum_repr x]
  simp only [path_apply,map_sum,map_smul,basis,smul_eq_mul]
  apply Differentiable.fun_sum
  intro i _
  unfold factor
  fun_prop

end PolarPath

variable (C)

theorem compact_curve (g : V ≃ₗ[ℂ] V) (hg : g ∈ C.complexK) :
    ∃ p, C.CompactCurve p ∧ p (-Complex.I) = g := by
  obtain ⟨D⟩ := spectrum C (show Function.Injective g.toLinearMap from g.injective)
  exact ⟨_,PolarPath.curve hg D,PolarPath.path_end hg D⟩

theorem compact_dense {f : (V ≃ₗ[ℂ] V) → ℂ}
    (hf : ∀ p, C.CompactCurve p → Differentiable ℂ (f ∘ p))
    (hk : ∀ k ∈ C.compactGroup, f k = 0) : ∀ g ∈ C.complexK, f g = 0 := by
  intro g hg
  obtain ⟨p,hp,rfl⟩ := C.compact_curve g hg
  have ha : AnalyticOnNhd ℂ (f ∘ p) Set.univ := fun x _ ↦ (hf p hp).analyticAt x
  have hz : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0:ℂ)) Set.univ := fun _ _ ↦ analyticAt_const
  have hs : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun x hx ↦ Complex.ofReal_injective.ne hx)
  have he := ha.eq_of_frequently_eq hz
    (hs.frequently (Eventually.of_forall (fun t ↦ hk _ (hp.real t))).frequently)
  exact congrFun he (-Complex.I)

end BMSZ.ClassicalSpace
