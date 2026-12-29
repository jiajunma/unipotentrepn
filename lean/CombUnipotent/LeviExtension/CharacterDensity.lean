import CombUnipotent.LeviExtension.CompactConvolution
import CombUnipotent.Theory.WavefrontColumnModel

/-! # Local character densities and finite rank convolution -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open GoodIntegral.OscillatorChoice.Rallis.CW.Images
open MeasureTheory Filter Topology
open scoped Classical


variable {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
  {D : CharacterSpace G} {π : Theory.Action G}

variable [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] [PolynormableSpace ℂ π.V]
  [FirstCountableTopology π.V]
  (hc : @CompleteSpace π.V (IsTopologicalAddGroup.rightUniformSpace _))
  (ha : ∀ x, Continuous fun g ↦ π.act g x)

/-- A single-group character assertion on the actual integrated
operators. Only a locally integrable density and its values are
specified. There is no presentation or choice of separating probes. -/
def CharacterDensity (μ : Measure G) (D : CharacterSpace G) (π : Theory.Action G) : Prop :=
  ∃ Θ : G → ℂ, LocallyIntegrable Θ μ ∧
    (∀ f : D.test, D.trace π f = ∫ g, f.val g * Θ g ∂μ) ∧
    ∀ (f : D.test) (T : π.V →L[ℂ] π.V), FiniteDimensional ℂ T.range →
      (∀ (x : π.V) (L : π.V →L[ℂ] ℂ), L (T x) = ∫ g, f.val g * L (π.act g x) ∂μ) →
      (∫ g, f.val g * Θ g ∂μ) = FiniteTrace.tr T.toLinearMap

include hc ha in
/-- For smooth compactly supported tests, local integrability already
implies integrability against each test. The remaining trace rule is
equivalent to the one on the integrated operators. -/
theorem density_iff (ht : ∀ f : D.test, Continuous f.val ∧ HasCompactSupport f.val) :
    CharacterDensity μ D π ↔ Column.Regular μ D π ∧ Column.FiniteRule μ D π := by
  rw [compact_trace_iff hc ha ht]
  constructor
  · rintro ⟨Θ,hΘ,e,b⟩
    refine ⟨⟨Θ,hΘ,fun f ↦ ⟨?_,e f⟩⟩,fun f T hT he ↦ (e f).trans (b f T hT he)⟩
    exact hΘ.integrable_smul_left_of_hasCompactSupport (ht f).1 (ht f).2
  · rintro ⟨⟨Θ,hΘ,e⟩,b⟩
    exact ⟨Θ,hΘ,fun f ↦ (e f).2,fun f T hT he ↦ (e f).2.symm.trans (b f T hT he)⟩

end BMSZ.Theory.LeviExtension
