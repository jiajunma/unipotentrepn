import CombUnipotent.Analysis.OpenCellCompactIwasawaSection

/-! # Data of a compact flag before a change of measure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0}
namespace Iwasawa

structure Flag (P : Subgroup J) (p : J → Ω) (i : K →* J) (δ : J → ℝ≥0) : Prop where
  projection : Continuous p
  quotient : ∀ a b, p a = p b ↔ a * b⁻¹ ∈ P
  compact : Continuous i
  onto : Function.Surjective (p ∘ i)
  multiplier : Continuous δ
  positive : ∀ a, 0 < δ a
  one : ∀ k, δ (i k) = 1
  covariant : ∀ a ∈ P, ∀ b, δ (a*b) = δ a * δ b

/-- Parabolic modulus with left Haar measure. -/
def Modulus {J : Type*} [Group J] [MeasurableSpace J] {P : Subgroup J}
    (δ : J → ℝ≥0) (dp : Measure P) : Prop :=
  ∀ a : P, ∀ f : P → ℝ≥0∞, Measurable f →
    (∫⁻ b, f (b*a) ∂dp) = (δ a : ℝ≥0∞) * ∫⁻ b, f b ∂dp

variable (R : Flag P p i δ)
include R

theorem Flag.decompose (x : J) : ∃ t : P, ∃ k, x = t * i k ∧ δ t = δ x := by
  obtain ⟨k,hk⟩ := R.onto (p x)
  let t : P := ⟨_,(R.quotient _ _).mp hk.symm⟩
  have e : x = t * i k := (inv_mul_cancel_right _ _).symm
  refine ⟨t,k,e,?_⟩
  rw [e,R.covariant _ t.prop,R.one,mul_one]

theorem Flag.left {a} (ha : a ∈ P) (b) : p (a*b) = p b :=
  (R.quotient _ _).mpr (by rwa [mul_inv_cancel_right])

theorem Flag.closed [T2Space Ω] : IsClosed (P : Set J) := by
  have he : (P : Set J) = {x | p x = p 1} := by
    ext x
    simp [R.quotient]
  rw [he]
  exact isClosed_eq R.projection continuous_const

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
