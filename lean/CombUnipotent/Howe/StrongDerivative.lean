import CombUnipotent.Howe.VariableOrbit

/-!
# Strong line derivatives in the original Fréchet space

Use the scalar mean value theorem and continuous dependence of the
candidate derivative. Convergence is along the full punctured filter.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Frechet ContinuousLinearMap Filter Topology

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]

theorem strong_slope {f g : ℝ → E} (hc : Continuous g)
    (hd : ∀ t (L : E →L[ℂ] ℂ), HasDerivAt (fun s ↦ L (f s)) (L (g t)) t) :
    Tendsto (fun t : ℝ ↦ (t:ℂ)⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 (g 0)) := by
  rw [(PolynormableSpace.withSeminorms ℂ E).tendsto_nhds]
  intro p ε hε
  let q := p.val
  have he : {t | q (g t - g 0) < ε/2} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt (p.prop.comp (hc.sub continuous_const)) continuous_const).mem_nhds
      (by simp [half_pos hε])
  obtain ⟨r, hr, hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) hr)] with t ht ht'
  have hn : t ≠ 0 := ht
  let y := f t - f 0 - (t:ℂ) • g 0
  obtain ⟨L, hL, hl⟩ := norming p.prop y
  let F (s : ℝ) := L (f s) - (s:ℂ) * L (g 0)
  have hf (s : ℝ) : HasDerivAt F (L (g s - g 0)) s := by
    simpa only [map_sub, Complex.ofReal_one, one_mul, F] using!
      (hd s L).sub ((hasDerivAt_id' s).ofReal_comp.mul_const (L (g 0)))
  have hb (s) (hs : s ∈ Metric.closedBall (0:ℝ) r) :
      ‖L (g s - g 0)‖ ≤ ε/2 := (hL _).trans (le_of_lt (hh hs))
  have hm := (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hf s).hasDerivWithinAt) hb (Metric.mem_closedBall_self hr.le) ht'
  have hy : L y = F t - F 0 := by
    simp only [y, F, map_sub, map_smul, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    abel
  have heq : (t:ℂ)⁻¹ • (f t - f 0) - g 0 = (t:ℂ)⁻¹ • y := by
    unfold y
    rw [smul_sub _ (f t - f 0), inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hn)]
  change q _ < ε
  rw [heq, map_smul_eq_mul, norm_inv, Complex.norm_real, inv_mul_lt_iff₀ (norm_pos_iff.mpr hn)]
  rw [← hy, hl, sub_zero] at hm
  rw [mul_comm (ε / 2)] at hm
  exact hm.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) (norm_pos_iff.mpr hn))

variable {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}

theorem strong_chart_line (c : Coordinates G B n)
    (hs : ∀ x, Continuous fun g ↦ π g x) (h : ∀ j, Generates π (c.d j) (D j))
    (x : E) (r : ℝ) (z v : Box n) :
    Tendsto (fun t : ℝ ↦ (t:ℂ)⁻¹ • (π (c.word (r • (z + t • v))) x - π (c.word (r • z)) x))
      (𝓝[≠] 0) (𝓝 (derived D (c.jac (r • z) (r • v)) (π (c.word (r • z)) x))) := by
  let u (t : ℝ) := r • (z + t • v)
  let f (t : ℝ) := π (c.word (u t)) x
  let g (t : ℝ) := derived D (c.jac (u t) (r • v)) (f t)
  have hu : Continuous u := by unfold u; fun_prop
  have hf : Continuous f := (hs x).comp (c.continuous_word.comp hu)
  have hg : Continuous g := by
    simp only [g, derived, sum_apply, smul_apply]
    refine continuous_finsetSum _ (fun j _ ↦ Continuous.smul ?_ ((D j).continuous.comp hf))
    exact ((continuous_apply j).comp ((c.jac_smooth.continuous.comp hu).clm_apply
      continuous_const)).ofReal
  have hd (t : ℝ) (L : E →L[ℂ] ℂ) : HasDerivAt (fun s ↦ L (f s)) (L (g t)) t := by
    have h' : HasDerivAt (fun s ↦ L (f (t+s))) (L (g t)) (t-t) := by
      rw [sub_self]
      simp only [f, u, add_smul, ← add_assoc]
      exact c.chart_line hs h x L r (z + t • v) v
    simpa only [add_sub_cancel] using h'.comp_sub_const t t
  simpa only [f, g, u, zero_smul, add_zero] using strong_slope hg hd

end BMSZ.Howe.Scale
