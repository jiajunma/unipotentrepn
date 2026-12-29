import CombUnipotent.LeviExtension.TraceOnImage

/-! # Vector convolution on the original locally convex representation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open GoodIntegral.OscillatorChoice.Rallis.CW.Images
open MeasureTheory Filter Topology
open scoped Classical


variable {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
  {D : CharacterSpace G} {π : Theory.Action G}

variable [TopologicalSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] [PolynormableSpace ℂ π.V]
  [FirstCountableTopology π.V]
  (hc : @CompleteSpace π.V (IsTopologicalAddGroup.rightUniformSpace _))
  (ha : ∀ x, Continuous fun g ↦ π.act g x)

include hc ha

/-- A continuous compactly supported test defines a vector integral
on a Fréchet representation. Use the original locally convex topology. -/
theorem convolution_exists {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (x : π.V) : ∃ y : π.V, ∀ L : π.V →L[ℂ] ℂ, L y = ∫ g, f g * L (π.act g x) ∂μ := by
  let : UniformSpace π.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup π.V := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace π.V := hc
  let : (uniformity π.V).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have h : SummableIn μ (fun g ↦ f g • π.act g x) :=
    SummableIn.of_compact (hf.smul (ha x)) hs.smul_right
  refine ⟨h.integral,fun L ↦ ?_⟩
  simpa only [map_smul, smul_eq_mul] using (h.represents L).2

/-- In this setting only the ordinary finite rank trace identity is
needed to supply the original scalar rule. -/
theorem compact_trace_iff (ht : ∀ f : D.test, Continuous f.val ∧ HasCompactSupport f.val) :
    Column.FiniteRule μ D π ↔ TraceOnImage μ D π := by
  have : SeparatingDual ℂ π.V := Analysis.SectionTen.Moment.separating
  exact finite_rule_iff fun f ↦ convolution_exists hc ha (ht f).1 (ht f).2

end BMSZ.Theory.LeviExtension
