import CombUnipotent.Analysis.StarGenerationFinite

/-! # A comparison of matrix coefficient norms on the compact finite dual -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay.Weight
open MeasureTheory Filter Topology QuotientDual OpenCell.Frechet

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [MeasurableMul G] {dg : Measure G} [dg.IsMulLeftInvariant]
  [OpensMeasurableSpace G] [SecondCountableTopology G] [SigmaFinite dg]
  {w : G → ℝ} (W : Weight dg w)

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

theorem seminorm_le {p : Seminorm ℂ X} {L : X →L[ℂ] ℂ} {C : ℝ}
    (h : ∀ x, p x ≤ 1 → ‖L x‖ ≤ C) (x : X) :
    ‖L x‖ ≤ p x * C := by
  have ht : Tendsto (fun ε : ℝ ↦ (p x + ε) * C) (𝓝[>] 0) (𝓝 (p x * C)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [add_zero] using
      (show Continuous (fun ε : ℝ ↦ (p x + ε) * C) by fun_prop).tendsto 0
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have ha := add_pos_of_nonneg_of_pos (apply_nonneg p x) hε
  have hh := h (((p x + ε : ℝ) : ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,inv_mul_le_iff₀ ha,
      mul_one]
    exact le_add_of_nonneg_right hε.le)
  rwa [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,
    inv_mul_le_iff₀ ha] at hh

omit [Group G] [MeasurableMul G] [IsTopologicalGroup G] [OpensMeasurableSpace G]
  [SecondCountableTopology G] [SigmaFinite dg] [dg.IsMulLeftInvariant] in
theorem lower_of_controlled {a : G → X}
    (h : ∀ n, ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ x, p x ≤ 1 → x ∈ closure (W.ball a n)) :
    W.Lower a := by
  intro n
  obtain ⟨p,hp,hq⟩ := h n
  refine ⟨p,hp,fun L hL ↦ seminorm_le fun x hx ↦ ?_⟩
  apply closure_minimal _ (isClosed_le L.continuous.norm continuous_const) (hq x hx)
  rintro y ⟨f,hf,hb,hy⟩
  have he := hy L
  change ‖L y‖ ≤ _
  rw [he.2]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono he.1.norm hL fun g ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb g) (norm_nonneg _)

variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {i : K →* G} {t : G →* X →L[ℂ] X} {v : X}

include dk in
theorem comparison (hi : Continuous i) (hw : ∀ k g, w (i k * g) = w g)
    (hc : ∀ x, Continuous fun g ↦ t g x) (hm : Moderate w t)
    (hX : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
    (h : W.FiniteLower i t v) : W.Lower (fun g ↦ t g v) := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := baire_of_complete hX
  let : Module ℝ X := Module.compHom X (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  let : LocallyConvexSpace ℝ X :=
    (PolynormableSpace.withSeminorms ℂ X).toLocallyConvexSpace
  refine W.lower_of_controlled (W.finite_controlled (dk := dk) hw hi hc h ?_)
  intro f hf
  have hI := rapid_summable hc hm hf v
  refine ⟨hI.integral,fun L ↦ ?_⟩
  simpa only [map_smul,smul_eq_mul] using hI.represents L

end BMSZ.Analysis.StarExact.Decay.Weight
