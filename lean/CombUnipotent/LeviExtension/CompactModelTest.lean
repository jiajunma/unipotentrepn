import CombUnipotent.Analysis.OpenCellInductionPicture
import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzProper

/-! # Small scalar tests on a proper family -/

namespace BMSZ.Theory.LeviExtension
open MeasureTheory Filter Topology
open scoped Classical

theorem chart_proper_near {X H : Type} [TopologicalSpace X] [TopologicalSpace H] {q : X → H} (hq : IsProperMap q)
    (y : H) {V : Set X} (ho : IsOpen V) (he : ∀ x, q x = y → x ∈ V) :
  ∃ U ∈ 𝓝 y, ∀ x, q x ∈ U → x ∈ V := by
  have hopen : IsOpen ((q '' Vᶜ)ᶜ) :=
    (hq.isClosedMap Vᶜ ho.isClosed_compl).isOpen_compl
  refine ⟨(q '' Vᶜ)ᶜ, hopen.mem_nhds ?_, ?_⟩
  · change y ∉ q '' Vᶜ
    rintro ⟨x, hx, hxy⟩
    exact hx (he x hxy)
  · intro x hx
    change q x ∉ q '' Vᶜ at hx
    by_contra hxV
    apply hx
    exact ⟨x, hxV, rfl⟩

theorem chart_positive_product {X H : Type} {q : X → H} {c : X → ℂ} {U : Set H}
    (hu : ∀ x, q x ∈ U → 0 < (c x).re)
    {f : H → ℝ} (hp : ∀ y, 0 ≤ f y)
    (hs : Function.support f ⊆ U) :
  ∀ x, 0 ≤ ((f (q x) : ℂ) * c x).re := by
  intro x
  rw [Complex.re_ofReal_mul]
  by_cases hz : f (q x) = 0
  · simp [hz]
  · exact mul_nonneg (hp _) (hu x (hs hz)).le

theorem chart_test_nonzero {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {c : X → ℂ} (hc : Continuous c)
    (hs : HasCompactSupport c)
    (hp : ∀ x, 0 ≤ (c x).re) (x : X) (he : c x = 1) :
  (∫ a, c a ∂μ) ≠ 0 := by
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) hs
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (x := x) hc.re hi.re hp (by simp [he])
  rw [integral_re hi] at hpos
  intro h
  simp [h] at hpos

theorem chart_test_pairing {X : Type} [MeasurableSpace X] (μ : Measure X) {J : Type} [Fintype J]
    (f : J → X → ℂ)
    (u : J → ℂ)
    (h : ∀ j, Integrable (f j) μ) :
  (∫ x, ∑ j, u j * f j x ∂μ) = ∑ j, u j * ∫ x, f j x ∂μ := by
  rw [integral_finsetSum Finset.univ (fun j _ ↦ (h j).const_mul (u j))]
  simp only [integral_const_mul]

theorem chart_overlap_test {G H S K V E : Type} [Group G] [Group H] [Group S] [Group K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (i : K →* H) (ι : G →* H) (η : S →* H) (θ : S → ℂ)
    (π : G →* (E →ₗ[ℂ] E)) (T : K →* (V →ₗ[ℂ] V)) (p : V →ₗ[ℂ] E)
    (h : ∀ g s k, ι g * η s = i k → ∀ v, p (T k v) = θ s • π g (p v))
    (k : K) (g : G) (s : S) (he : (i k)⁻¹ * (ι g * η s) = 1) (v : V) :
  θ s • π g (p (T k⁻¹ v)) = p v := by
  have e : ι g * η s = i k := by
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using
      congrArg (fun x : H => i k * x) he
  have hmul : T k * T k⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc
    θ s • π g (p (T k⁻¹ v)) = p (T k (T k⁻¹ v)) :=
      (h g s k e (T k⁻¹ v)).symm
    _ = p ((T k * T k⁻¹) v) := rfl
    _ = p ((1 : V →ₗ[ℂ] V) v) := by rw [hmul]
    _ = p v := rfl

end BMSZ.Theory.LeviExtension
