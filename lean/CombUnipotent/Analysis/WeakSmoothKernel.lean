import CombUnipotent.Analysis.WeakSmooth
import Mathlib.Topology.UrysohnsLemma

/-!
# Positive kernels tending to a point mass on a compact space

The same kernel is used in the two variables. Normalization controls the
averages uniformly even when the suprema of the kernels diverge.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}

structure Kernel (ν : Measure Y) where
  weight : C(Y,ℝ)
  nonneg : ∀ y, 0 ≤ weight y
  mass : (∫ y, weight y ∂ν) = 1

namespace Kernel
variable (a : Kernel ν)

def toComplex : C(Y,ℂ) :=
  ⟨fun y ↦ (a.weight y : ℂ),Complex.continuous_ofReal.comp a.weight.continuous⟩

def density (p : Y × Y) : ℝ := a.weight p.1 * a.weight p.2

theorem density_nonneg (p : Y × Y) : 0 ≤ a.density p :=
  mul_nonneg (a.nonneg _) (a.nonneg _)

theorem continuous_density : Continuous a.density :=
  (a.weight.continuous.comp continuous_fst).mul (a.weight.continuous.comp continuous_snd)

def average (F : Y × Y → ℂ) : ℂ :=
  ∫ p, (a.density p : ℂ) * F p ∂(ν.prod ν)

variable [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure ν]

theorem integrable_density : Integrable a.density (ν.prod ν) :=
  a.continuous_density.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem density_mass : (∫ p, a.density p ∂(ν.prod ν)) = 1 := by
  unfold density
  rw [integral_prod_mul,a.mass,mul_one]

theorem bound {F : Y × Y → ℂ} {b : ℝ}
    (h : ∀ p, a.weight p.1 ≠ 0 → a.weight p.2 ≠ 0 → ‖F p‖ ≤ b) :
    ‖a.average F‖ ≤ b := by
  refine (norm_integral_le_of_norm_le (a.integrable_density.mul_const b)
    (ae_of_all _ fun p ↦ ?_)).trans_eq ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (a.density_nonneg _)]
    by_cases h₁ : a.weight p.1 = 0
    · simp [density,h₁]
    by_cases h₂ : a.weight p.2 = 0
    · simp [density,h₂]
    exact mul_le_mul_of_nonneg_left (h p h₁ h₂) (a.density_nonneg _)
  · rw [integral_mul_const,a.density_mass,one_mul]

theorem sub_const {F : Y × Y → ℂ} (hf : Continuous F) (z : ℂ) :
    a.average F - z = a.average (fun p ↦ F p - z) := by
  have hi : Integrable (fun p ↦ (a.density p : ℂ) * F p) (ν.prod ν) :=
    ((Complex.continuous_ofReal.comp a.continuous_density).mul hf).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hz : Integrable (fun p ↦ (a.density p : ℂ) * z) (ν.prod ν) :=
    ((Complex.continuous_ofReal.comp a.continuous_density).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [average,mul_sub,integral_sub hi hz,integral_mul_const,integral_complex_ofReal,
    a.density_mass,Complex.ofReal_one,one_mul]

variable [T2Space Y]

omit [SecondCountableTopology Y] in
theorem supported (ν : Measure Y) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (y : Y) {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ a : Kernel ν, ∀ x, a.weight x ≠ 0 → x ∈ U := by
  obtain ⟨V,hVU,hV,hy⟩ := mem_nhds_iff.mp hU
  have hd : Disjoint ({y} : Set Y) Vᶜ := Set.disjoint_singleton_left.mpr (not_not.mpr hy)
  obtain ⟨φ,h₁,h₀,hc,hn⟩ := exists_continuous_one_zero_of_isCompact
    isCompact_singleton hV.isClosed_compl hd
  let M := ∫ t, φ t ∂ν
  have hM : 0 < M := φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun t ↦ (hn t).1) ((show φ y = 1 from h₁ (Set.mem_singleton y)).trans_ne one_ne_zero)
  let w : C(Y,ℝ) := ⟨fun t ↦ M⁻¹ * φ t, continuous_const.mul φ.continuous⟩
  have hw : (∫ t, w t ∂ν) = 1 := by
    rw [show (fun t ↦ w t) = fun t ↦ M⁻¹ * φ t from rfl,integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  refine ⟨⟨w,fun t ↦ mul_nonneg (inv_nonneg.mpr hM.le) (hn t).1,hw⟩,fun x hx ↦ ?_⟩
  apply hVU
  by_contra h
  exact hx (show M⁻¹ * φ x = 0 by rw [show φ x = 0 from h₀ h,mul_zero])

theorem approximation (ν : Measure Y) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] (y : Y) :
    ∃ a : ℕ → Kernel ν, ∀ F : Y × Y → ℂ, Continuous F →
      Tendsto (fun n ↦ (a n).average F) atTop (𝓝 (F (y,y))) := by
  obtain ⟨U,hU⟩ := (𝓝 y).exists_antitone_basis
  choose a ha using fun n ↦ supported ν y (hU.mem n)
  refine ⟨a,fun F hf ↦ Metric.tendsto_nhds.mpr fun ε he ↦ ?_⟩
  have h : {p | dist (F p) (F (y,y)) < ε/2} ∈ 𝓝 (y,y) :=
    Metric.tendsto_nhds.mp (hf.tendsto (y,y)) _ (half_pos he)
  rw [nhds_prod_eq] at h
  obtain ⟨V,hV,W,hW,hs⟩ := mem_prod_iff.mp h
  filter_upwards [hU.eventually_subset hV,hU.eventually_subset hW] with n hn hn'
  rw [dist_eq_norm,(a n).sub_const hf]
  refine lt_of_le_of_lt ((a n).bound ?_) (half_lt_self he)
  intro p h₁ h₂
  rw [← dist_eq_norm]
  exact le_of_lt (show dist (F p) (F (y,y)) < ε/2 from
    hs (a := p) ⟨hn (ha n _ h₁),hn' (ha n _ h₂)⟩)

end Kernel
end BMSZ.Analysis.Positive
