import CombUnipotent.Analysis.HeisenbergGrowth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth scalar tests of the Heisenberg action

Evaluation derivatives are promoted to derivatives against every tempered
distribution by integration in the complete Schwartz space. We also give
the calculus lemma used to pass from lines to a Fréchet derivative.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory OpenCell.Frechet Filter Topology
open scoped ContDiff

theorem derivative_from_lines {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ} {D : X → X →L[ℝ] ℂ} (hc : Continuous D)
    (hd : ∀ a v, HasDerivAt (fun t : ℝ ↦ f (a + t • v)) (D a v) 0) (a : X) :
    HasFDerivAt f (D a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := a)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  let g (s : ℝ) := f (a+s • v) - s • D a v
  have hg (s : ℝ) : HasDerivAt g ((D (a+s • v) - D a) v) s := by
    have h : HasDerivAt (fun t : ℝ ↦ f (a + s • v + t • v)) (D (a+s • v) v) (s-s) := by
      rw [sub_self]; exact hd _ _
    have h' : HasDerivAt (fun t : ℝ ↦ f (a+t • v)) (D (a+s • v) v) s := by
      simpa only [add_assoc,← add_smul,add_sub_cancel] using h.comp_sub_const s s
    have hh := h'.sub ((hasDerivAt_id' s).smul_const (D a v))
    rw [one_smul] at hh
    exact hh
  have hh (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : ‖deriv g s‖ ≤ ε * ‖v‖ := by
    rw [(hg s).deriv]
    refine ((D (a+s • v)-D a).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hu
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hg s).differentiableAt)
    hh (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [g,zero_smul,one_smul,sub_zero,add_zero,norm_one,mul_one,sub_right_comm] using he

attribute [local instance] Kernel.schwartz_poly
variable {l : ℕ}

theorem test_of_pointwise {f d : ℝ → Model l} (hc : Continuous d)
    (hd : ∀ x t, HasDerivAt (fun s ↦ f s x) (d t x) t)
    (L : Model l →L[ℂ] ℂ) (t : ℝ) : HasDerivAt (fun s ↦ L (f s)) (L (d t)) t := by
  have : (uniformity (Model l)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hs (a b : ℝ) : SummableIn (volume.restrict (Set.Ioc a b)) d :=
    SummableIn.of_bound hc.stronglyMeasurable fun p hp ↦
      ⟨fun s ↦ p (d s),(hp.comp hc).integrableOn_Ioc,fun _ ↦ le_rfl⟩
  let I (s : ℝ) := (hs 0 s).integral - (hs s 0).integral
  have hi (s : ℝ) (M : Model l →L[ℂ] ℂ) : M (I s) = ∫ r in (0:ℝ)..s, M (d r) := by
    unfold I
    rw [map_sub,((hs 0 s).represents M).2,((hs s 0).represents M).2]
    rfl
  have he (s : ℝ) : f s - f 0 = I s := by
    ext x
    have ht := hi s (OpenCell.Kernel.point x)
    change I s x = ∫ r in (0:ℝ)..s, d r x at ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd x r)
      (((OpenCell.Kernel.point x).continuous.comp hc).intervalIntegrable _ _)] at ht
    exact ht.symm
  have hh (s : ℝ) : L (f s) = (∫ r in (0:ℝ)..s, L (d r)) + L (f 0) := by
    rw [← hi,← he,map_sub,sub_add_cancel]
  have h := L.continuous.comp hc
  rw [funext hh]
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).add_const _

theorem ray_test (q p : Coord l) (u : Model l) (L : Model l →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun r ↦ L (rho (rayPoint q p r) u))
      (L (rho (rayPoint q p t) (generator q p u))) t := by
  refine test_of_pointwise (f := fun r ↦ rho (rayPoint q p r) u)
    (d := fun r ↦ rho (rayPoint q p r) (generator q p u)) ?_ (rayPoint_deriv q p u) L t
  have hq : Continuous (fun r : ℝ ↦ (r • q,r • p,(0:ℝ))) :=
    (continuous_id.smul continuous_const).prodMk
      ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hc := (rho_joint (l := l)).comp (hq.prodMk (continuous_const (y := generator q p u)))
  exact hc

end BMSZ.Analysis.Heisenberg
