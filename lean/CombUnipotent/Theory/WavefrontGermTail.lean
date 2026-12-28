import CombUnipotent.Theory.WavefrontGermIntegrable

/-! # Uniform rapid decay of the cutoff discrepancy after nilradical integration -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {ν : Measure (Vertical C P)} {b : ℕ}

theorem tail (H : Haar ν b) (φ : SchwartzMap (Chart V) ℂ)
    (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
    ∀ (x : Chart V) (χ : Vertical C P → ℂ),
      (∀ v, ‖χ v‖ ≤ 2) →
      (∀ v, χ v ≠ 0 → 1 + ‖chart v.R‖ ≤ D * ‖act x v‖) →
      ‖∫ v, χ v * φ (t⁻¹ • act x v) ∂ν‖ ≤ K * t ^ m := by
  obtain ⟨d,hd⟩ := H.decay
  obtain ⟨A,hA,h⟩ := decay_with_weight φ m d hD
  have hw (v : Vertical C P) : 0 ≤ weight d v := by unfold weight; positivity
  have hi : 0 ≤ ∫ v, weight d v ∂ν := integral_nonneg hw
  refine ⟨2*A*(∫ v, weight d v ∂ν),by positivity,?_⟩
  intro t ht ht' x χ hχ hk
  apply (norm_integral_le_of_norm_le (hd.const_mul (2*A*t^(m+d))) ?_).trans
  · rw [integral_const_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le ht' (Nat.le_add_right _ _)) (by positivity)
  refine Eventually.of_forall fun v ↦ ?_
  by_cases he : χ v = 0
  · rw [he,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (hw v)
  rw [norm_mul,mul_assoc,mul_assoc]
  exact mul_le_mul (hχ v) (by
    rw [← mul_assoc]
    exact h t ht (act x v) _ (by simp) (hk v he)) (norm_nonneg _) (by norm_num)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
