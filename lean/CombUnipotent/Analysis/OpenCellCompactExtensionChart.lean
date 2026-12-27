import CombUnipotent.Analysis.OpenCellCompactExtensionOpen

/-! # Scalar extension from the subgroup and control of boundary values -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {J H : Type*} [Group J] [Group H] {P : Subgroup J} {b : H →* J}
variable {K R : Type*} [Group K] {i : K →* J} {y : R → H} {w : R → ℝ}
  {c : P →* ℂ} {u : J → ℂ} {f : H → ℂ}

def Compatible (b : H →* J) (c : P →* ℂ) (f : H → ℂ) : Prop :=
  ∀ t : P, ∀ x y, b x = t*b y → f x = c t * f y

def extendsByZero (b : H →* J) (c : P →* ℂ) (f : H → ℂ) (x : J) : ℂ :=
  if h : x ∈ cell P b then c h.choose * f h.choose_spec.choose else 0

theorem eval (hf : Compatible b c f) (t : P) (x : H) :
    extendsByZero b c f (t*b x) = c t * f x := by
  have h := mem (b := b) t x
  unfold extendsByZero
  rw [dite_eq_left h]
  have e : b x = ↑(t⁻¹*h.choose) * b h.choose_spec.choose := by
    rw [Subgroup.coe_mul,mul_assoc,← h.choose_spec.choose_spec,Subgroup.coe_inv,
      inv_mul_cancel_left]
  rw [hf _ _ _ e,← mul_assoc,← map_mul,mul_inv_cancel_left]

theorem base (hf : Compatible b c f) : (extendsByZero b c f) ∘ b = f := by
  ext x
  simpa using eval hf 1 x

structure Section (b : H →* J) (c : P →* ℂ) (u : J → ℂ) : Prop where
  left : ∀ t : P, ∀ x, u (t*x) = c t * u x
  outside : ∀ x, x ∉ cell P b → u x = 0

theorem section_of_compatible (hf : Compatible b c f) : Section b c (extendsByZero b c f) := by
  have ho (x) (hx : x ∉ cell P b) : extendsByZero b c f x = 0 := by simp [extendsByZero,hx]
  refine ⟨fun t x ↦ ?_,ho⟩
  by_cases h : x ∈ cell P b
  · obtain ⟨s,y,rfl⟩ := h
    rw [← mul_assoc,← Subgroup.coe_mul,eval hf,eval hf,map_mul,mul_assoc]
  · rw [ho _ (mt (stable _ _).mp h),ho _ h,mul_zero]

def Fast (y : R → H) (w : R → ℝ) (f : H → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ z, w z ^ n * ‖f (y z)‖ ≤ C

def Grows (y : R → H) (w : R → ℝ) (f : H → ℂ) : Prop :=
  ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z, ‖f (y z)‖ ≤ C * w z ^ n

variable [TopologicalSpace R] [TopologicalSpace J] [TopologicalSpace K] [TopologicalSpace H]

structure Atlas (b : H →* J) (c : P →* ℂ) (i : K →* J) (y : R → H) (w : R → ℝ) : Prop where
  subgroup : Continuous b
  compact : Continuous i
  character : Continuous c
  representatives : Continuous y
  closed : IsClosed (P : Set J)
  isOpen : IsOpen (cell P b)
  onto : ∀ x ∈ cell P b, ∃ t : P, ∃ z, x = t * b (y z)
  proper : ∀ M, IsCompact {z | w z ≤ M}
  one : ∀ z, 1 ≤ w z
  growth : ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (t : P) z k, i k = t * b (y z) →
    ‖c t‖ ≤ C * w z ^ n

variable (A : Atlas b c i y w)
include A

theorem Atlas.tail (h : Section b c u) (hf : Fast y w (u ∘ b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ k, ε ≤ ‖u (i k)‖ → ∃ z, w z ≤ M ∧ i k * (b (y z))⁻¹ ∈ P := by
  obtain ⟨d,C,hC,hc⟩ := A.growth
  obtain ⟨D,hD⟩ := hf (d+1)
  refine ⟨C*D/ε,fun k hk ↦ ?_⟩
  have h₁ : i k ∈ cell P b := by
    by_contra hn
    rw [h.outside _ hn,norm_zero] at hk
    exact hε.not_ge hk
  obtain ⟨t,z,e⟩ := A.onto _ h₁
  refine ⟨z,?_,by rw [e,mul_inv_cancel_right]; exact t.prop⟩
  apply (le_div_iff₀ hε).mpr
  have hp : 0 ≤ w z := zero_le_one.trans (A.one _)
  calc
    _ ≤ w z * (C * w z ^ d * ‖u (b (y z))‖) := by
      refine mul_le_mul_of_nonneg_left (hk.trans ?_) hp
      rw [e,h.left,norm_mul]
      exact mul_le_mul_of_nonneg_right (hc t z k e) (norm_nonneg _)
    _ = C * (w z ^ (d+1) * ‖u (b (y z))‖) := by rw [pow_succ]; ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left (hD z) hC

end Extension
end Compact
end BMSZ.Analysis.OpenCell
