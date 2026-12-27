import CombUnipotent.Analysis.OpenCellClosureTheorem

/-! # Passage of scalar cutoff limits to the completed tensor product -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Only pure tensors are tested. The bound is uniform in the cutoff index,
one variable is already fixed, and the algebraic limit is known. -/
theorem tensor_limit {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q)
    (f : ℕ → CompletedTensor E F →L[ℂ] ℂ) (g : CompletedTensor E F →L[ℂ] ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ n x y, ‖f n (pureTensor x y)‖ ≤ p x * q y * c)
    (ht : ∀ x y, Tendsto (fun n ↦ f n (pureTensor x y)) atTop (𝓝 (g (pureTensor x y))))
    (z : CompletedTensor E F) :
    Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := by
  let r := q.comp ((c:ℂ) • (LinearMap.id : F →ₗ[ℂ] F))
  have hr : Continuous r := by
    change Continuous (fun x ↦ q ((c:ℂ) • x))
    simp only [map_smul_eq_mul]
    exact continuous_const.mul hq
  have he (y) : r y = q y * c := by
    change q ((c:ℂ) • y) = _
    rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg hc,mul_comm]
  have h (n) (z : CompletedTensor E F) : ‖f n z‖ ≤ tensorGauge hp hr z := by
    refine Completion.induction_on z (isClosed_le (f n).continuous.norm
      (continuous_tensorGauge hp hr)) ?_
    intro w
    let l := (f n).comp (Completion.toComplL (α := Projective E F))
    rw [tensorGauge,completedGauge_coe]
    change ((normSeminorm ℂ ℂ).comp l.toLinearMap) w ≤ _
    apply (tensorGenerators p r).le_gauge _ _ w
    rintro ⟨x,y⟩
    change ‖f n (pureTensor x y)‖ ≤ p x * r y
    rw [he,← mul_assoc]
    exact hu n x y
  have ha (w : Projective E F) :
      Tendsto (fun n ↦ f n w) atTop (𝓝 (g w)) := by
    induction w using Projective.induct with
    | h x y => exact ht x y
    | ha x y hx hy => simpa only [Completion.coe_add,map_add] using hx.add hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc' : Continuous (fun w ↦ tensorGauge hp hr (z-w) + ‖g (z-w)‖) :=
    ((continuous_tensorGauge hp hr).comp (continuous_const.sub continuous_id)).add (g.continuous.comp (continuous_const.sub continuous_id)).norm
  obtain ⟨w,hw⟩ := Completion.denseRange_coe.exists_mem_open
    (isOpen_lt hc' (continuous_const (y := ε/2))) ⟨z,by simp [half_pos hε]⟩
  change tensorGauge hp hr (z-w) + ‖g (z-w)‖ < ε/2 at hw
  filter_upwards [Metric.tendsto_nhds.mp (ha w) _ (half_pos hε)] with n hn
  have hh := h n (z-w)
  rw [map_sub,← dist_eq_norm] at hh
  rw [map_sub g,← dist_eq_norm] at hw
  exact (dist_triangle4 _ (f n w) (g w) _).trans_lt (by rw [dist_comm (g w)]; linarith)

end Compact
end BMSZ.Analysis.OpenCell
