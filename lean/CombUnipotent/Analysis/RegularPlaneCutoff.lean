import CombUnipotent.Analysis.RegularPlane

/-! # Normalized compact cutoffs on a group with linear volume growth -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]

def Approximation (dg : Measure G) : Prop :=
  ∀ C : Set G, IsCompact C → ∀ ε : ℝ, 0 < ε →
    ∃ φ : G → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      ∀ g ∈ C, |(∫ x, φ x * φ (g⁻¹*x) ∂dg) - 1| ≤ ε

namespace Length
variable (L : Length dg) {R : ℝ}

theorem difference (R : ℝ) (g : G) :
    |(∫ x, L.tent R x * L.tent R (g⁻¹*x) ∂dg) - ∫ x, L.tent R x ^ 2 ∂dg| ≤
      L.l g * ∫ x, L.tent R x ∂dg := by
  have hi : Integrable (fun x ↦ L.tent R x * L.tent R (g⁻¹*x)) dg :=
    ((L.continuous R).mul ((L.continuous R).comp
      (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (L.support R).mul_right
  rw [← integral_sub hi (L.int_sq R),← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hi.sub (L.int_sq R)).norm ((L.int R).const_mul (L.l g)) ?_)
  intro x
  have ht : 0 ≤ L.tent R x := le_max_left _ _
  change ‖L.tent R x * L.tent R (g⁻¹*x) - L.tent R x ^ 2‖ ≤ _
  rw [sq,← mul_sub,norm_mul,Real.norm_of_nonneg ht,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (L.change R g x) ht

theorem small (hr : 0 < R) {g : G} {ε : ℝ} (he : 0 < ε) (hg : 16 * L.l g ≤ ε*R) :
    |(∫ x, L.tent R x * L.tent R (g⁻¹*x) ∂dg) - ∫ x, L.tent R x ^ 2 ∂dg| ≤
      ε * ∫ x, L.tent R x ^ 2 ∂dg := by
  refine (L.difference R g).trans ((mul_le_mul_of_nonneg_left
    (L.upper hr) (L.nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.lower hr) he.le)
  have hc := L.pos
  linarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ L.c*R^2 by positivity)]

theorem approximation (L : Length dg) : Approximation dg := by
  intro C hC ε he
  obtain ⟨M,hM⟩ := (hC.image L.cont).bddAbove
  let R := (16 * |M| + 1)/ε
  have hr : 0 < R := by unfold R; positivity
  let A := ∫ x, L.tent R x ^ 2 ∂dg
  have ha : 0 < A := by
    have hc := L.pos
    exact lt_of_lt_of_le (by positivity) (L.lower hr)
  let b := (Real.sqrt A)⁻¹
  have hb : b*b = A⁻¹ := by rw [show b*b = b^2 by ring]; simp [b,Real.sq_sqrt ha.le]
  refine ⟨fun x ↦ b * L.tent R x,continuous_const.mul (L.continuous R),
    (L.support R).mul_left,fun x ↦ mul_nonneg (by unfold b; positivity) (le_max_left _ _),
    fun g hg ↦ ?_⟩
  have hu : 16 * L.l g ≤ ε*R := by
    rw [show ε*R = 16 * |M| + 1 from mul_div_cancel₀ _ he.ne']
    linarith [(hM (Set.mem_image_of_mem _ hg) : L.l g ≤ M),le_abs_self M]
  have hi (x) : b * L.tent R x * (b * L.tent R (g⁻¹*x)) =
      A⁻¹ * (L.tent R x * L.tent R (g⁻¹*x)) := by rw [← hb]; ring
  simp_rw [hi]
  rw [integral_const_mul,← inv_mul_cancel₀ ha.ne',← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_comm A]
  exact L.small hr he hu

end Length
end BMSZ.Analysis.Positive.RegularPlane
