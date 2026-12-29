import CombUnipotent.Howe.AxisEstimate
import CombUnipotent.Howe.ScaleIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Normalized local averages

The radius in the unscaled variable can be chosen arbitrarily small.
The first order estimate is uniform over all profiles in the given ball.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.OpenCell.Frechet MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff

variable {n : ℕ}

/-- Mass one with no loss in the absolute integral. -/
structure Profile (n : ℕ) (b : ℝ) where
  f : 𝓢(Box n, ℂ)
  mass : ∫ x, f x = 1
  absMass : ∫ x, ‖f x‖ = 1
  bound : ∀ x, f x ≠ 0 → ‖x‖ ≤ b

def profile (n : ℕ) (b : ℝ) (hb : 0 < b) : Profile n b := by
  let β : ContDiffBump (0 : Box n) := ⟨b/2, b, half_pos hb, half_lt_self hb⟩
  have hc : HasCompactSupport (fun x ↦ (β.normed volume x : ℂ)) :=
    (β.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp β.contDiff_normed), ?_, ?_, ?_⟩
  · change (∫ x, (β.normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal, β.integral_normed, Complex.ofReal_one]
  · change (∫ x, ‖(β.normed volume x : ℂ)‖) = 1
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (β.nonneg_normed _)]
    exact β.integral_normed
  intro x hx
  change (β.normed volume x : ℂ) ≠ 0 at hx
  have hm : x ∈ Function.support (β.normed volume) :=
    fun h ↦ hx (by rw [h, Complex.ofReal_zero])
  rw [β.support_normed_eq, Metric.mem_ball, dist_zero_right] at hm
  exact hm.le

variable {G B E : Type} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  (c : Coordinates G B n)

theorem shrink_ball {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : Box n, ‖x‖ ≤ b →
      (Window.unit c).f (h • x) = 1 ∧ ‖h • x‖ ≤ 1 := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Window.unit_near c).and (show ∀ᶠ x : Box n in 𝓝 0, ‖x‖ ≤ 1 from
      by simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show ∀ᶠ x : Box n in 𝓝 0, x ∈ Metric.closedBall (0:Box n) 1 from
          Metric.closedBall_mem_nhds _ one_pos)))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hb)] with h hh x hx
  apply hr'
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hh.1.le]
  exact (mul_le_mul_of_nonneg_left hx hh.1.le).trans ((lt_div_iff₀ hb).mp hh.2).le

variable [IsTopologicalGroup G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))

include hd in
theorem first_error (q : Controlled π) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ (φ : Profile n b) (v : E) (R : ℝ), 0 ≤ R → (∀ j, q.p (D j v) ≤ R) →
        q.p (v - (Window.unit c).smear hs h φ.f v) ≤ C * b * h * R := by
  obtain ⟨C, hc, hC⟩ := word_bound q c.d (fun j ↦ c.dir (axis j)) D hd
  refine ⟨C, hc, fun b hb ↦ ?_⟩
  filter_upwards [shrink_ball c hb, self_mem_nhdsWithin] with h hh hp φ v R hR hv
  have ht : 0 < h := hp
  let a := Window.unit c
  obtain ⟨L, hL, he⟩ := norming q.cont (v - a.smear hs h φ.f v)
  obtain ⟨hi, hi'⟩ := a.applied hs h φ.f v L
  have heq : L v = ∫ x, φ.f x * L v := by rw [integral_mul_const, φ.mass, one_mul]
  have heq' : C * b * h * R = ∫ x, ‖φ.f x‖ * (C * b * h * R) := by
    rw [integral_mul_const, φ.absMass, one_mul]
  rw [← he, map_sub, hi', heq, ← integral_sub ((φ.f.integrable).mul_const _) hi, heq']
  refine norm_integral_le_of_norm_le ((φ.f.integrable).norm.mul_const _) (.of_forall fun x ↦ ?_)
  by_cases hx : φ.f x = 0
  · simp [Window.density, hx]
  obtain ⟨h₁, h₂⟩ := hh x (φ.bound x hx)
  rw [Window.density, h₁, one_mul, ← mul_sub, norm_mul, norm_sub_rev, ← map_sub]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((hL _).trans (hC v R hR hv _ h₂)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (φ.bound x hx) ht.le)
    (mul_nonneg hc.le hR)).trans_eq (by ring)

end BMSZ.Howe.Scale
