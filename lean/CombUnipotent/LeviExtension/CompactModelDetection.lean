import CombUnipotent.LeviExtension.CompactModelTest
import CombUnipotent.Analysis.NativeRallisDetection

/-! # Detecting an entire compact fibre by one smooth test -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical

variable {X H : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace H] [Group H]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [MeasurableSpace X] [BorelSpace X] [Group H] in
theorem chart_proper_test {q : X → H} (hq : IsProperMap q)
    {f : H → ℂ} (hf : HasCompactSupport f) (c : X → ℂ) :
    HasCompactSupport (fun x ↦ f (q x) * c x) := by
  apply HasCompactSupport.of_support_subset_isCompact (hq.isCompact_preimage hf.isCompact)
  intro x hx
  apply subset_tsupport f
  intro he
  exact hx (by change f (q x) * c x = 0; rw [show f (q x) = 0 from he,zero_mul])

/-- Tests on one sheet of the group can be supported near one.
This is the scalar test space with all derivatives along one-parameter
subgroups. -/
def compactTests (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∀ U ∈ 𝓝 (1 : H), ∃ b : H → ℝ, (fun h ↦ (b h : ℂ)) ∈ testFunctions H ∧
    b 1 = 1 ∧ (∀ h, 0 ≤ b h) ∧ Function.support b ⊆ U

open Analysis.SectionTen.InductionStep

theorem compactTests_native {R : ClassicalGroup} (a : R.CoverData) :
    compactTests R.G :=
  fun _ h ↦ GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary.Hecke.native_test a h

/-- If a continuous weight is one along the whole fibre of one, a
single nonnegative scalar test on the target gives nonzero pairing. -/
theorem scalar_detection (h : compactTests H) {q : X → H} (hq : IsProperMap q)
    (x₀ : X) (h₀ : q x₀ = 1) {c : X → ℂ} (hc : Continuous c)
    (he : ∀ x, q x = 1 → c x = 1) :
    ∃ b : testFunctions H, (∫ x, b.val (q x) * c x ∂μ) ≠ 0 := by
  have ho : IsOpen {x | 0 < (c x).re} :=
    isOpen_lt (continuous_const (y := (0:ℝ))) hc.re
  obtain ⟨U,hU,hu⟩ := chart_proper_near hq 1 ho (fun x hx ↦ by
    change 0 < (c x).re
    simp only [he x hx,Complex.one_re,zero_lt_one])
  obtain ⟨b,hb,h1,hp,hs⟩ := h U hU
  refine ⟨⟨_,hb⟩, chart_test_nonzero
    ((hb.2.continuous.comp hq.continuous).mul hc)
    (chart_proper_test hq hb.1 c)
    (chart_positive_product (c := c) hu hp hs) x₀ ?_⟩
  simp only [h₀,h1,he x₀ h₀,Complex.ofReal_one,mul_one]

end BMSZ.Theory.LeviExtension
