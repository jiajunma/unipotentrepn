import CombUnipotent.Theory.WavefrontBoundaryContract

/-! # A compact shell covers the punctured normal ball under iteration -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ENNReal

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {A : N ≃L[ℝ] N} {r R : ℝ}

def normalShell (A : N ≃L[ℝ] N) (R : ℝ) : Set N :=
  Metric.closedBall (0 : N) R \ A '' Metric.ball 0 R

theorem normalShell_compact [ProperSpace N] (A : N ≃L[ℝ] N) (R : ℝ) :
    IsCompact (normalShell A R) :=
  (isCompact_closedBall _ _).diff (A.isOpenMap _ Metric.isOpen_ball)

theorem normalShell_ne_zero (hR : 0 < R) {x : N} (hx : x ∈ normalShell A R) : x ≠ 0 := by
  rintro rfl
  exact hx.2 ⟨0,Metric.mem_ball_self hR,A.map_zero⟩

theorem normalBall_stable (hr : r < 1) (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖) :
    Set.MapsTo A (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  exact (hA x).trans ((mul_le_of_le_one_left (norm_nonneg _) hr.le).trans hx)

theorem normalShell_cover (hr₀ : 0 ≤ r) (hr : r < 1) (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖)
    {x : N} (hx : x ∈ Metric.closedBall 0 R) (hne : x ≠ 0) :
    x ∈ ⋃ n : ℕ, A^[n] '' normalShell A R := by
  by_contra h
  have hpre (n : ℕ) : x ∈ A^[n] '' Metric.closedBall 0 R := by
    induction n with
    | zero => exact ⟨x,hx,rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ih
      have hp : y ∈ A '' Metric.ball 0 R := by
        by_contra hp'
        exact h (Set.mem_iUnion.mpr ⟨n,y,⟨hy,hp'⟩,he⟩)
      obtain ⟨z,hz,rfl⟩ := hp
      exact ⟨z,Metric.ball_subset_closedBall hz,by simpa only [Function.iterate_succ_apply] using he⟩
  have hb (n : ℕ) (y : N) : ‖A^[n] y‖ ≤ r ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (hA _).trans (mul_le_mul_of_nonneg_left ih hr₀)
  have he : ∀ᶠ n : ℕ in atTop, r ^ n * R < ‖x‖ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).mul_const R).eventually
      (gt_mem_nhds (by simpa using norm_pos_iff.mpr hne))
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨y,hy,hy'⟩ := hpre n
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  exact hn.not_ge (hy' ▸ (hb n y).trans (mul_le_mul_of_nonneg_left hy (pow_nonneg hr₀ _)))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
