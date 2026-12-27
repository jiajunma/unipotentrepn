import CombUnipotent.Analysis.OpenCellCompactTenLine

/-! # Invertibility along the elementary quaternionic family -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
namespace Siegel
namespace Quaternionic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (J : V →ₗ⋆[ℂ] V) (hJ : ∀ x, J (J x) = -x)

theorem independent {a b c d : ℂ} (h : a ≠ 0 ∨ b ≠ 0)
    (h₁ : c * a - d * b = 0) (h₂ : c * conj b + d * conj a = 0) :
    c = 0 ∧ d = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show c * (a * conj a + b * conj b) = 0 from ?_)).resolve_right
      (norm_ne h)
    linear_combination conj a * h₁ + b * h₂
  · apply (mul_eq_zero.mp (show d * (a * conj a + b * conj b) = 0 from ?_)).resolve_right
      (norm_ne h)
    linear_combination -conj b * h₁ + a * h₂

variable (f : V →ₗ[ℂ] ℂ)

def step (d : V) : V →ₗ[ℂ] V where
  toFun v := v + (f v • d - conj (f (J v)) • J d)
  map_add' x y := by simp only [map_add,add_smul]; abel
  map_smul' c x := by
    simp only [map_smulₛₗ,map_mul,starRingEnd_self_apply,RingHom.id_apply,smul_eq_mul,
      RingHom.id_apply,smul_add,smul_sub,smul_smul]

include hJ in
theorem commute (d v : V) : step J f d (J v) = J (step J f d v) := by
  simp only [step,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_smulₛₗ,
    starRingEnd_self_apply,hJ,map_neg,neg_smul,smul_neg]
  abel

include hJ in
theorem unit [FiniteDimensional ℂ V] (d x : V) (h : f (step J f d x) ≠ 0) :
    IsUnit (step J f d) := by
  have hn : 1+f d ≠ 0 ∨ f (J d) ≠ 0 := by
    by_contra! hy
    apply h
    simp only [step,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_smul,smul_eq_mul,hy.2]
    linear_combination f x * hy.1
  rw [Module.End.isUnit_iff]
  refine (fun hi ↦ ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩) ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨h₁,h₂⟩ := independent hn (c := f v) (d := conj (f (J v))) (by
    have he := congrArg f hv
    simp only [step,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_smul,smul_eq_mul,map_zero] at he
    linear_combination he) (by
    have he := congrArg (fun y ↦ conj (f y)) (commute J hJ f d v)
    simp only [hv,map_zero] at he
    simp only [step,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_smul,hJ,map_neg,
      map_mul,starRingEnd_self_apply,smul_eq_mul] at he
    rw [map_add,map_one]
    linear_combination he)
  simpa only [step,LinearMap.coe_mk,AddHom.coe_mk,h₁,h₂,zero_smul,sub_self,add_zero] using hv

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
