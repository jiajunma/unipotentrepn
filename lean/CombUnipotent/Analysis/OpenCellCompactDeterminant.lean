import CombUnipotent.Analysis.OpenCellCompactWitt

/-! # The determinant and the reciprocal character on the compact stabilizer -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H S X : Type*} [Group G] [Group H] [Group S] [Group X]
  {ι : G →* H} {η : S →* H} {κ : X →* H}
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H]
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic ι η κ}

theorem determinant (Y : Gram.Witt Q A B Z) (hB : Continuous (graph B))
    (hk : Continuous κ) {s k} (hs : η s = κ k) :
    |(Gram.restriction Y.l (B (η s))).det| = 1 := by
  let f : S →* ℝ := {
    toFun t := (Y.isotropic t).det
    map_one' := by rw [map_one]; exact LinearMap.det_id
    map_mul' t u := by rw [map_mul]; exact LinearMap.det_comp _ _ }
  have h : Continuous fun k ↦ |(Gram.restriction Y.l (B (κ k))).det| :=
    (ContinuousLinearMap.continuous_det.comp
      ((Gram.restriction Y.l).continuous.comp (hB.fst.comp hk))).abs
  obtain ⟨C,hC⟩ := (isCompact_range h).bddAbove
  have h₁ (s k) (hs : η s = κ k) : |f s| ≤ 1 := by
    by_contra! hh
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hh
    apply hn.not_ge
    rw [← abs_pow,← map_pow]
    change |(Gram.restriction Y.l (B (η (s^n)))).det| ≤ C
    rw [map_pow,hs,← map_pow]
    exact hC (Set.mem_range_self _)
  refine le_antisymm (h₁ _ _ hs) ?_
  have ht := h₁ s⁻¹ k⁻¹ (by rw [map_inv,map_inv,hs])
  calc
    1 = |f s * f s⁻¹| := by rw [← map_mul,mul_inv_cancel,map_one,abs_one]
    _ ≤ |f s| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht

theorem opposite (Y : Gram.Witt Q A B Z) (hB : Continuous (graph B))
    (hk : Continuous κ) {θ θ' : S → ℂ} {a b : ℝ}
    (hθ : ∀ s, ‖θ s‖ = |(Gram.restriction Y.l (B (η s))).det| ^ a)
    (ht : ∀ s, θ s * θ' s = ↑(|(Gram.restriction Y.l (B (η s))).det| ^ b))
    {s k} (hs : η s = κ k) :
    ‖θ s‖ = 1 ∧ starRingEnd ℂ (θ' s) = θ s := by
  have hn : ‖θ s‖ = 1 := by rw [hθ,determinant Y hB hk hs,Real.one_rpow]
  have hp : θ s * θ' s = 1 := by rw [ht,determinant Y hB hk hs,Real.one_rpow,Complex.ofReal_one]
  have hc : θ s * starRingEnd ℂ (θ s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]
  have he : θ' s = starRingEnd ℂ (θ s) :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hp) (hp.trans hc.symm)
  exact ⟨hn,by rw [he,starRingEnd_self_apply]⟩
end Compact
end BMSZ.Analysis.OpenCell
