import CombUnipotent.Howe.OrbitControl
import CombUnipotent.Analysis.OpenCellCompactHaarWord

/-!
# Weak derivatives and the displacement in a product of directions

Use Hahn--Banach only on the displacement. The resulting estimate uses
the original seminorm on each first derivative of the input vector.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Frechet
open Filter Topology

def Generates {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (π : G →* (E →L[ℂ] E)) (d : ℝ → G) (D : E →L[ℂ] E) : Prop :=
  ∀ x (L : E →L[ℂ] ℂ) t, HasDerivAt (fun s ↦ L (π (d s) x)) (L (π (d t) (D x))) t

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] {π : G →* (E →L[ℂ] E)} {d : ℝ → G}
  {D : E →L[ℂ] E}

theorem generator [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
    (hd : Direction d) (h : Closure.Weak (π ∘ d)) : ∃ D, Generates π d D := by
  obtain ⟨D, hD⟩ := h.derivative
  exact ⟨D, direction_derivative hd h hD⟩

omit [PolynormableSpace ℂ E] in
theorem axis_cost (a : Controlled π) (hd : Direction d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖t‖ ≤ 1 → a.cost (d t) ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0:ℝ) 1).image
    (a.continuous.comp hd.cont)).bddAbove
  have h (t : ℝ) (ht : ‖t‖ ≤ 1) : a.cost (d t) ≤ C := hC
    ⟨t, by simpa only [Metric.mem_closedBall, dist_zero_right] using ht, rfl⟩
  exact ⟨C, (a.pos _).trans_le (h 0 (by simp)), h⟩

theorem axis_bound (a : Controlled π) (hd : Direction d) (h : Generates π d D)
    {C : ℝ} (hc : ∀ t : ℝ, ‖t‖ ≤ 1 → a.cost (d t) ≤ C)
    (x : E) {t : ℝ} (ht : ‖t‖ ≤ 1) :
    a.p (π (d t) x - x) ≤ C * a.p (D x) * ‖t‖ := by
  obtain ⟨L, hL, he⟩ := norming a.cont (π (d t) x - x)
  have hb (s : ℝ) (hs : s ∈ Metric.closedBall (0:ℝ) 1) :
      ‖L (π (d s) (D x))‖ ≤ C * a.p (D x) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hs
    exact (hL _).trans ((a.bound _ _).trans
      (mul_le_mul_of_nonneg_right (hc s hs) (apply_nonneg _ _)))
  have hy : t ∈ Metric.closedBall (0:ℝ) 1 := by simpa using ht
  have hm := (convex_closedBall (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (h x L s).hasDerivWithinAt) hb (Metric.mem_closedBall_self zero_le_one) hy
  rw [← he, map_sub]
  simpa only [hd.zero, map_one, one_apply_eq_self, sub_zero] using hm

theorem word_bound (a : Controlled π) {n : ℕ} (d : Fin n → ℝ → G)
    (hd : ∀ j, Direction (d j)) (D : Fin n → E →L[ℂ] E) (h : ∀ j, Generates π (d j) (D j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (R : ℝ), 0 ≤ R → (∀ j, a.p (D j x) ≤ R) →
      ∀ t : Fin n → ℝ, ‖t‖ ≤ 1 → a.p (π (MatrixBox.word d t) x - x) ≤ C * R * ‖t‖ := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, fun x R hR _ t _ ↦ ?_⟩
    change a.p (π 1 x - x) ≤ _
    rw [map_one, one_apply_eq_self, sub_self, map_zero]
    positivity
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := axis_cost a (hd 0)
    let d' (j : Fin n) := d j.succ
    obtain ⟨B, hB, hb⟩ := ih d' (fun j ↦ hd _) (fun j ↦ D j.succ) (fun j ↦ h _)
    refine ⟨C * B + C, by positivity, fun x R hR hx t ht ↦ ?_⟩
    let u (j : Fin n) := t j.succ
    have hu : ‖u‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j ↦ norm_le_pi_norm t j.succ)
    have ht₀ := (norm_le_pi_norm t 0).trans ht
    let g := d 0 (t 0)
    have h₁ := (a.bound g (π (MatrixBox.word d' u) x - x)).trans
      (mul_le_mul (hc _ ht₀) ((hb x R hR (fun j ↦ hx _) u (hu.trans ht)).trans
        (mul_le_mul_of_nonneg_left hu (mul_nonneg hB.le hR))) (apply_nonneg _ _) hC.le)
    have h₂ := (axis_bound a (hd 0) (h 0) hc x ht₀).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hx 0) hC.le) (norm_le_pi_norm t 0)
        (norm_nonneg _) (mul_nonneg hC.le hR))
    have e : π (MatrixBox.word d t) x - x =
        π g (π (MatrixBox.word d' u) x - x) + (π g x - x) := by
      rw [map_sub, sub_add_sub_cancel, ← mul_apply_eq_comp, ← map_mul]
      rfl
    rw [e]
    exact (map_add_le_add a.p _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end BMSZ.Howe.Scale
