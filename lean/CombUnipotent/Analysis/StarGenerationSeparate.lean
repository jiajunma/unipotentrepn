import CombUnipotent.Analysis.StarGenerationKernel

/-! # Equivariant convex separation using only compact finite functionals -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay
open MeasureTheory Filter Topology QuotientDual

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  {X G : Type*} [Group G] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] {t : G →* X →L[ℂ] X} {i : K →* G}
  [ContinuousSMul ℂ X] [BaireSpace X] [FirstCountableTopology X]

include dk in
theorem finite_separation (ht : ∀ x, Continuous fun k ↦ t (i k) x)
    {B : Set X} (hs : ∀ k y, y ∈ B → t (i k) y ∈ B)
    {x : X} {L : X →L[ℂ] ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hx : r < (L x).re) (hb : ∀ y ∈ B, (L y).re ≤ r) :
    ∃ (T : X →L[ℂ] ℂ) (s : ℝ), CompactFunctional i t T ∧ 0 ≤ s ∧
      s < (T x).re ∧ ∀ y ∈ B, (T y).re ≤ s := by
  let a (k : K) := L (t (i k) x) - r
  have ha : Continuous a := (L.continuous.comp (ht x)).sub continuous_const
  have h₀ : 0 < (a 1).re := by
    simp only [a,map_one,Complex.sub_re,Complex.ofReal_re]
    exact sub_pos.mpr hx
  obtain ⟨κ,hk,hk',hf,he⟩ := positive_kernel ha h₀ dk
  obtain ⟨T,hT,hT'⟩ := finite_functional (dk := dk) ht L
    (Complex.continuous_ofReal.comp hk) hf
  let s := ∫ k, κ k * r ∂dk
  refine ⟨T,s,hT,integral_nonneg fun k ↦ mul_nonneg (hk' k) hr,?_⟩
  have h₁ : Integrable (fun k ↦ κ k * r) dk :=
    (hk.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ (y : X) : Integrable (fun k ↦ κ k * (L (t (i k) y)).re) dk :=
    (hk.mul (L.continuous.comp (ht y)).re).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₃ (y : X) : (T y).re = ∫ k, κ k * (L (t (i k) y)).re ∂dk := by
    have h : Integrable (fun k ↦ (κ k:ℂ) * L (t (i k) y)) dk :=
      ((Complex.continuous_ofReal.comp hk).mul (L.continuous.comp (ht y))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hT']
    exact (integral_re h).symm.trans (integral_congr_ae (ae_of_all _ fun k ↦ by
      change ((κ k:ℂ) * _).re = _
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]))
  constructor
  · simp only [a,Complex.sub_re,Complex.ofReal_re,mul_sub,integral_sub (h₂ x) h₁] at he
    rw [h₃]
    exact sub_pos.mp he
  intro y hy
  rw [h₃]
  exact integral_mono (h₂ y) h₁ fun k ↦ mul_le_mul_of_nonneg_left (hb _ (hs k y hy)) (hk' k)

end BMSZ.Analysis.StarExact.Decay
