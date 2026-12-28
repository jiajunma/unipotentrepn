import CombUnipotent.Theory.WavefrontSheetCompare
import CombUnipotent.Theory.DistributionCharacter

/-! # An arbitrarily high order Schwartz bound away from a common cutoff -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem decay (φ : SchwartzMap E ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ x : E,
      ‖x‖ ^ n * ‖φ (t⁻¹ • x)‖ ≤ C * t ^ n := by
  obtain ⟨C,hC,h⟩ := φ.decay n 0
  refine ⟨C,hC,?_⟩
  intro t ht x
  have he : ‖t⁻¹ • x‖ ^ n * ‖φ (t⁻¹ • x)‖ ≤ C := by
    simpa using h (t⁻¹ • x)
  rw [norm_smul,norm_inv,Real.norm_of_nonneg ht.le,mul_pow,inv_pow,mul_assoc] at he
  rw [mul_comm C]
  exact (inv_mul_le_iff₀ (pow_pos ht n)).mp he

theorem decay_with_weight (φ : SchwartzMap E ℂ) (m d : ℕ) {D : ℝ} (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ (x : E) (r : ℝ), 1 ≤ r →
      r ≤ D * ‖x‖ → ‖φ (t⁻¹ • x)‖ ≤ C * t ^ (m+d) * (r^d)⁻¹ := by
  obtain ⟨A,hA,h⟩ := decay φ (m+d)
  refine ⟨D^(m+d) * A,by positivity,?_⟩
  intro t ht x r hr hx
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hr) d),mul_comm]
  have hr' : r^d ≤ D^(m+d) * ‖x‖^(m+d) := by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ hr (Nat.le_add_left d m)).trans
      (pow_le_pow_left₀ (zero_le_one.trans hr) hx _)
  apply (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht x) (by positivity)

end

end BMSZ.Theory.WavefrontRow.Incidence.Germs
