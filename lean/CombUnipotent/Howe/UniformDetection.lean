import CombUnipotent.Analysis.PositivePeterSeparation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Testing equicontinuous coefficients by finite compact kernels

An equicontinuous bounded sequence that has absolute value one at the
identity cannot converge to zero against every finite compact kernel.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell Analysis.QuotientDual Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem zero_test (F : ℕ → K → ℂ) (hc : ∀ n, Continuous (F n)) (he : Equicontinuous F)
    {C : ℝ} (hb : ∀ n k, ‖F n k‖ ≤ C) (hv : ∀ n, ‖F n 1‖ = 1)
    (hz : ∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
      Tendsto (fun n ↦ ∫ k, κ k * F n k ∂dk) atTop (𝓝 0)) : False := by
  let f (n : ℕ) : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨F n, hc n⟩
  have ec : Equicontinuous (fun h : Set.range f ↦ (h.val : K → ℂ)) := by
    intro k
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (he k) ε hε] with u hu
    rintro ⟨_, n, rfl⟩
    exact hu n
  have ha := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C)
    (isCompact_closedBall _ _) (Set.range f) (by
      rintro _ k ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb n k) ec
  obtain ⟨x, _, s, hs, ht⟩ := ha.tendsto_subseq (x := f)
    (fun n ↦ subset_closure (Set.mem_range_self n))
  have hx (k : K) : Tendsto (fun n ↦ F (s n) k) atTop (𝓝 (x k)) :=
    ((continuous_eval_const k).tendsto x).comp ht
  have hz' : x 1 = 0 := by
    apply Kernels.detect (dk := dk) (Kernels.separates_compact K) x.continuous
    intro κ hκ hfin
    refine tendsto_nhds_unique ?_ ((hz κ hκ hfin).comp hs.tendsto_atTop)
    exact tendsto_integral_filter_of_dominated_convergence
      (bound := fun k ↦ ‖κ k‖ * C) (F := fun n k ↦ κ k * F (s n) k)
      (f := fun k ↦ κ k * x k)
      (.of_forall fun n ↦ (hκ.mul (hc (s n))).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _ k) (norm_nonneg _))
      ((hκ.norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (.of_forall fun k ↦ tendsto_const_nhds.mul (hx k))
  have : ‖x 1‖ = 1 := tendsto_nhds_unique (hx 1).norm
    (by simpa only [hv] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))
  simp [hz'] at this

end BMSZ.Howe.Scale
