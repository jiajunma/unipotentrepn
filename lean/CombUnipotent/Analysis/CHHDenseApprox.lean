import CombUnipotent.Analysis.CHHDenseMixed
import Mathlib.Topology.UrysohnsLemma

/-! # Compactly supported approximate identities for a strongly continuous action -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  (hτ : ∀ z, Continuous fun g ↦ τ g z)

include hτ
theorem joint : Continuous fun z : G × Q ↦ τ z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have h₁ := Metric.tendsto_nhds.mp
    (show Tendsto (fun w : G × Q ↦ τ w.1 z.2) (𝓝 z) (𝓝 (τ z.1 z.2)) from
      ((hτ z.2).comp continuous_fst).continuousAt) _ (half_pos he)
  have h₂ := Metric.tendsto_nhds.mp
    (show Tendsto Prod.snd (𝓝 z) (𝓝 z.2) from continuous_snd.continuousAt) _ (half_pos he)
  filter_upwards [h₁,h₂] with w hw hw'
  refine lt_of_le_of_lt (dist_triangle (τ w.1 w.2) (τ w.1 z.2) (τ z.1 z.2)) ?_
  rw [(τ w.1).isometry.dist_eq]
  exact lt_of_lt_of_eq (add_lt_add hw' hw) (add_halves ε)

variable {D : Set G} {r : ℕ}

theorem matrix_continuous : Continuous fun v : Fin r → Q ↦ matrix D τ hτ v v := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦
    ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact ((continuous_apply i).comp continuous_fst).inner ((joint hτ).comp
    ((continuous_subtypeVal.comp continuous_snd).prodMk ((continuous_apply j).comp continuous_fst)))

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure] [CompleteSpace Q]

theorem approximate_one [IsTopologicalGroup G] (v : Q) {ε : ℝ} (he : 0 < ε) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ‖(∫ g, f g • τ g v ∂dg) - v‖ ≤ ε := by
  let B := {g | ε ≤ ‖τ g v - v‖}
  have hb : IsClosed B := isClosed_le continuous_const ((hτ v).sub continuous_const).norm
  have hd : Disjoint ({1} : Set G) B := by
    rw [Set.disjoint_singleton_left]
    simpa [B] using he.not_ge
  obtain ⟨φ,h₁,h₀,hc,hn⟩ := exists_continuous_one_zero_of_isCompact
    isCompact_singleton hb hd
  let M := ∫ g, φ g ∂dg
  have hM : 0 < M := φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun g ↦ (hn g).1) ((show φ 1 = 1 from h₁ (Set.mem_singleton 1)).trans_ne one_ne_zero)
  let w := fun g ↦ M⁻¹ * φ g
  have hw : Continuous w := continuous_const.mul φ.continuous
  have hk : HasCompactSupport w := hc.mul_left
  have hn' (g : G) : 0 ≤ w g := mul_nonneg (inv_nonneg.mpr hM.le) (hn g).1
  have hi : Integrable w dg := hw.integrable_of_hasCompactSupport hk
  have hu : (∫ g, w g ∂dg) = 1 := by
    rw [show w = fun g ↦ M⁻¹ * φ g from rfl,integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  refine ⟨fun g ↦ (w g : ℂ),Complex.continuous_ofReal.comp hw,
    hk.comp_left (by simp : ((↑) : ℝ → ℂ) 0 = 0),?_⟩
  have hv : Integrable (fun g ↦ w g • τ g v) dg :=
    (hw.smul (hτ v)).integrable_of_hasCompactSupport hk.smul_right
  have hv' : (∫ g, w g • v ∂dg) = v := by rw [integral_smul_const,hu,one_smul]
  simp only [Complex.coe_smul]
  conv_lhs => arg 1; rhs; rw [← hv']
  rw [← integral_sub hv (hi.smul_const v)]
  refine le_trans (norm_integral_le_of_norm_le (hi.mul_const ε) (ae_of_all _ fun g ↦ ?_)) ?_
  · change ‖w g • τ g v - w g • v‖ ≤ w g * ε
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hn' g)]
    by_cases h : g ∈ B
    · simp [w,show φ g = 0 from h₀ h]
    · exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hn' g)
  · rw [integral_mul_const,hu,one_mul]

end BMSZ.Analysis.Positive.CHH
