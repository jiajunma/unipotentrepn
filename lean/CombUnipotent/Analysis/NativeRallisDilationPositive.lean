import CombUnipotent.Analysis.NativeRallisDilationTaper

/-! # A single compact polynomial weight normalizes every integral in the sequence -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical


variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  [dk.IsOpenPosMeasure] {d : K → ℝ} {Z : ℕ → K → ℂ} {a b ε : ℝ}

theorem polynomial_lower (hd : Continuous d) (h₀ : ∀ x, 0 ≤ d x)
    {x₀ : K} (hi : d x₀ = 0) (hc : ∀ n, Continuous (Z n)) (ha : 0 < a)
    (hb : 0 ≤ b) (hZ : ∀ n x, ‖Z n x‖ ≤ b)
    (he : 0 < ε) (hp : ∀ x, d x < ε → ∀ n, a ≤ (Z n x).re) :
    ∃ (D E : ℝ) (j : ℕ) (c : ℝ), E < D ∧ 0 < c ∧
      ∀ n, c ≤ ‖∫ x, Z n x * ((taper D E (d x) ^ j : ℝ) : ℂ) ∂dk‖ := by
  obtain ⟨w,hw⟩ := (isCompact_range hd).bddAbove
  let D := max w ε + 1
  let E := ε/2
  have hD : 2*E < D := by unfold D E; linarith [le_max_right w ε]
  have hE : 0 < E := by unfold E; positivity
  have hDE : E < D := by linarith
  have ht (x) : d x ≤ D := (hw ⟨x,rfl⟩).trans
    ((le_max_left w ε).trans (le_add_of_nonneg_right zero_le_one))
  let f (x : K) := a * tent E (d x)
  have hf : Continuous f := by unfold f tent; fun_prop
  have hfi := hf.integrable_of_hasCompactSupport (μ := dk) (HasCompactSupport.of_compactSpace _)
  let q := ∫ x, f x ∂dk
  have hq : 0 < q := integral_pos_of_integrable_nonneg_ne_zero (x := x₀) hf hfi
    (fun _ ↦ mul_nonneg ha.le (le_max_left _ _)) (by simp [f,tent,hi,ha.ne'])
  let r := taper D E (2*E)
  have hr : Tendsto (fun j : ℕ ↦ dk.real Set.univ * (b * r^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (taper_nonneg hDE hD.le)
      (taper_lt hE hD)).const_mul b |>.const_mul (dk.real Set.univ)
  obtain ⟨j,hj⟩ := (hr.eventually (gt_mem_nhds (half_pos hq))).exists
  refine ⟨D,E,j,q/2,hDE,half_pos hq,fun n ↦ ?_⟩
  let g (x : K) := Z n x * ((taper D E (d x) ^ j : ℝ) : ℂ)
  have hg : Continuous g := by unfold g taper; fun_prop
  have hgi := hg.integrable_of_hasCompactSupport (μ := dk) (HasCompactSupport.of_compactSpace _)
  have hl : (∫ x, f x - b * r^j ∂dk) ≤ ∫ x, (g x).re ∂dk := by
    apply integral_mono (hfi.sub (integrable_const _)) hgi.re
    intro x
    change f x - b * r^j ≤ (Z n x * ((taper D E (d x) ^ j : ℝ) : ℂ)).re
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact taper_le hE hD (h₀ x) (ht x) ha.le hb
      ((abs_le.mp ((Complex.abs_re_le_norm _).trans (hZ n x))).1)
      (fun hx ↦ hp x (by unfold E at hx; linarith) n) j
  have heq : (∫ x, (g x).re ∂dk) = (∫ x, g x ∂dk).re := integral_re hgi
  rw [integral_sub hfi (integrable_const _),integral_const,smul_eq_mul,heq] at hl
  refine le_trans (b := (∫ x, g x ∂dk).re) ?_ (Complex.re_le_norm _)
  change q - dk.real Set.univ * (b * r^j) ≤ (∫ x, g x ∂dk).re at hl
  linarith

end BMSZ.Analysis.StarExact.Dilation
