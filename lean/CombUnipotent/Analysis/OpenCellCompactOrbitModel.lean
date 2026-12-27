import CombUnipotent.Analysis.OpenCellCompactOrbitWeight

/-! # The ambient parabolic projection and its compact normalization -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}

/-- Iwasawa coordinates with the normalized, positive multiplier, evaluated on
the group by declaring it trivial on compact representatives. -/
structure OrbitModel (P : Subgroup J) (p : J → Ω) (i : K →* J)
    (δ : J → ℝ≥0) (dk : Measure K) : Prop where
  projection : Continuous p
  quotient : ∀ a b, p a = p b ↔ a * b⁻¹ ∈ P
  compact : Continuous i
  onto : Function.Surjective (p ∘ i)
  multiplier : Continuous δ
  positive : ∀ a, 0 < δ a
  one : ∀ k, δ (i k) = 1
  covariant : ∀ a ∈ P, ∀ b, δ (a*b) = δ a * δ b
  jacobian : ∀ g, ∃ b : Change dk, ∀ k,
    p (i (b.move k)) = p (i k * g) ∧ b.jac k = δ (i k * g)

namespace OrbitModel
variable (R : OrbitModel P p i δ dk)
include R

theorem left {a} (ha : a ∈ P) (b) : p (a*b) = p b :=
  (R.quotient _ _).mpr (by rwa [mul_inv_cancel_right])

theorem right {a b} (h : p a = p b) (c) : p (a*c) = p (b*c) := by
  rw [R.quotient,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (R.quotient _ _).mp h

theorem ratio {a b} (h : p a = p b) :
    δ a = δ (a*b⁻¹) * δ b := by
  rw [← R.covariant _ ((R.quotient _ _).mp h),inv_mul_cancel_right]

theorem factor {a : J} {k : K} (h : p a = p (i k)) (g : J) :
    δ (a*g) = δ (i k*g) * δ a := by
  have e : δ a = δ (a*(i k)⁻¹) := by rw [R.ratio h,R.one,mul_one]
  rw [R.ratio (R.right h g),mul_inv_rev,← mul_assoc,mul_inv_cancel_right,e,mul_comm]

theorem unity {a : J} (ha : a ∈ P) {S : Set J} (hs : IsCompact S)
    (h : ∀ n : ℕ, a^n ∈ S) (h' : ∀ n : ℕ, a⁻¹^n ∈ S) : δ a = 1 := by
  obtain ⟨C,hC⟩ := hs.bddAbove_image R.multiplier.continuousOn
  have hb (x : J) (hx : x ∈ P) (ht : ∀ n : ℕ, x^n ∈ S) : δ x ≤ 1 := by
    have e (n : ℕ) : δ (x^n) = δ x ^ n := by
      induction n with
      | zero => simpa only [pow_zero,map_one] using R.one 1
      | succ n ih => rw [pow_succ',R.covariant x hx,ih,pow_succ']
    by_contra! hv
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hv
    rw [← e] at hn
    exact hn.not_ge (hC (Set.mem_image_of_mem _ (ht n)))
  apply le_antisymm (hb _ ha h)
  have e : δ 1 = 1 := by simpa using R.one 1
  have eh : δ a * δ a⁻¹ = 1 := by rw [← R.covariant _ ha,mul_inv_cancel,e]
  exact eh.ge.trans ((mul_le_mul_right (hb _ (P.inv_mem ha) h') _).trans_eq (mul_one _))

end OrbitModel

end Compact
end BMSZ.Analysis.OpenCell
