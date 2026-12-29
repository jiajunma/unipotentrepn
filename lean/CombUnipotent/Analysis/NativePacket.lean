import CombUnipotent.Analysis.HeisenbergAverages

/-!
# Local bounds for differentiation of the rank-one packet formula

The central coordinate of a displacement is quadratic. Keeping the
weight after a bounded family of linear changes of coordinates gives
a single integrable majorant for the entire family of derivatives.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel

open OpenCell.Kernel MeasureTheory Filter Topology
open scoped SchwartzMap

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]

theorem quadratic_bound [FiniteDimensional ℝ X]
    {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {f g : X → F} (hf : Continuous f) (hg : Continuous g)
    (ha : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (hb : ∀ (r : ℝ) x, g (r • x) = (r^2) • g x)
    (p : Seminorm ℝ F) (hp : Continuous p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, p (f x + g x) ≤ C * wt x ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:X) 1).bddAbove_image
    ((hp.comp hf).add (hp.comp hg)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  let r := wt x
  have hr : 0 < r := wt_pos _
  let y := r⁻¹ • x
  have hy : y ∈ Metric.closedBall (0:X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, show y = _ from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have h : p (f y) + p (g y) ≤ max C 0 := (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have e : x = r • y := (smul_inv_smul₀ hr.ne' x).symm
  calc
    _ = p (r • f y + r^2 • g y) := by conv_lhs => rw [e, ha, hb]
    _ ≤ p (r • f y) + p (r^2 • g y) := map_add_le_add _ _ _
    _ ≤ r^2 * (p (f y) + p (g y)) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr,
        abs_of_nonneg (sq_nonneg r), mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (wt_one x) (by decide : (2:ℕ) ≠ 0)) (apply_nonneg _ _)) _
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq (mul_comm _ _)

variable {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {A : Y → F} {d : Z → X} {B : ℝ → X →L[ℝ] Y}

/-- A uniform polynomial estimate with a seminorm chosen by the test. -/
theorem Polynomial.family (h : Polynomial A)
    (hd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖d z‖ ≤ M * wt z ^ 2)
    (hc : Continuous B) (p : Seminorm ℂ F) (hp : Continuous p) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ z,
      p (A (B t (d z))) ≤ C * wt z ^ k := by
  obtain ⟨k, r, hr, hb⟩ := h.bound p hp
  obtain ⟨M, hM, hm⟩ := hd
  obtain ⟨N, hn⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hN := (norm_nonneg _).trans (hn 0 (by constructor <;> norm_num))
  refine ⟨2*k, r * (1 + N*M)^k, by positivity, fun t ht z ↦ ?_⟩
  have h₀ : 1 ≤ wt z ^ 2 := one_le_pow₀ (wt_one z)
  have h₁ : ‖B t (d z)‖ ≤ N * (M * wt z ^ 2) :=
    ((B t).le_opNorm _).trans (mul_le_mul (hn _ ht) (hm z) (norm_nonneg _) hN)
  have h₂ : wt (B t (d z)) ≤ (1 + N*M) * wt z ^ 2 := by
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add h₀ h₁
  refine (hb _).trans ?_
  rw [pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos _).le h₂ _) hr

theorem Polynomial.at_zero (h : Polynomial A) (hd : Continuous d)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖d z‖ ≤ M * wt z ^ 2) (hc : Continuous B) :
    Polynomial fun z ↦ A (B 0 (d z)) := by
  refine ⟨h.continuous.comp ((B 0).continuous.comp hd), fun p hp ↦ ?_⟩
  obtain ⟨k,C,hC,hb⟩ := h.family hb hc p hp
  exact ⟨k,C,hC,hb 0 (by constructor <;> norm_num)⟩

end BMSZ.Analysis.Heisenberg.Kernel
