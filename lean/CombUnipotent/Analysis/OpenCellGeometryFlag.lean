import CombUnipotent.Analysis.OpenCellGeometryDerivatives

/-! # Separation in the compact picture by smooth scalar test functions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Topology ContDiff
open scoped ComplexConjugate

variable {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {z : X → Z}

/-- The coefficient need only be continuous and constant on the fibers
of the flag coordinate z. The test functions themselves are smooth. -/
theorem separate_smooth (hz : Continuous z)
    {f : X → ℂ} (hf : Continuous f) (hfz : ∀ x y, z x = z y → f x = f y)
    (h : ∀ b : Z → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ x, (b (z x) : ℂ) * f x ∂ν) = 0) (x : X) : f x = 0 := by
  by_contra hx
  let a (y : X) := f y * conj (f x)
  have ha : Continuous a := hf.mul continuous_const
  have h₀ : 0 < (a x).re := by
    simp only [a,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  let S := {y | (a y).re ≤ 0}
  have hS : IsCompact S := (isClosed_le ha.re continuous_const).isCompact
  have hm : z x ∉ z '' S := by
    rintro ⟨y,hy,he⟩
    change (f y * conj (f x)).re ≤ 0 at hy
    rw [hfz _ _ he] at hy
    exact h₀.not_ge hy
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp ((hS.image hz).isClosed.isOpen_compl.mem_nhds hm)
  let b : ContDiffBump (z x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hp (y : X) : 0 ≤ b (z y) * (a y).re := by
    by_cases hy : z y ∈ Metric.ball (z x) r
    · exact mul_nonneg b.nonneg (le_of_not_ge (fun hh ↦ hd hy ⟨y,hh,rfl⟩))
    · rw [b.zero_of_le_dist (le_of_not_gt hy),zero_mul]
  have hc : Continuous (fun y ↦ (b (z y) : ℂ) * a y) :=
    (b.continuous.comp hz).ofReal.mul ha
  have he := integral_re (hc.integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _))
  have hzero : (∫ y, (b (z y) : ℂ) * a y ∂ν) = 0 := by
    simp only [a,← mul_assoc,integral_mul_const,
      h b b.contDiff b.hasCompactSupport,zero_mul]
  rw [hzero,map_zero] at he
  change (∫ y, ((b (z y) : ℂ) * a y).re ∂ν) = 0 at he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  have hc' := (b.continuous.comp hz).mul ha.re
  have hne : b (z x) * (a x).re ≠ 0 := by
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),one_mul]
    exact h₀.ne'
  exact (integral_pos_of_integrable_nonneg_ne_zero (μ := ν) (x := x) hc'
    (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hp hne).ne' he

end BMSZ.Analysis.OpenCell.Induction
