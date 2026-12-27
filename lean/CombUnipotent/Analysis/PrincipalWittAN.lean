import CombUnipotent.Analysis.PrincipalWittRoot

/-! # Pushforward from the full quaternionic source group to AN -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Roots
open MeasureTheory MeasureTheory.Measure Real Set Polar BMSZ.Analysis.Positive Witt
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G]
    {B K : Subgroup G} {D : Frame B K} (R : Roots D)

def radial (g : G) : ℝ := rangeAN (R.an.symm (D.β g))

theorem radial_cont : Continuous R.radial :=
  range_cont.comp (R.an.symm.continuous.comp D.cont_β)

theorem radial_nonneg (g : G) : 0 ≤ R.radial g := sourceDistance_nonneg _ _ _

variable [IsTopologicalGroup G] [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

def scalar : ℝ := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : IsHaarMeasure (dg.map D.split.symm) := D.toANCoordinates.haar dg
  have : IsHaarMeasure R.haar := R.isHaar
  exact ↑(haarScalarFactor (dg.map D.split.symm) (dk.prod R.haar))

omit [CompactSpace K] [IsProbabilityMeasure dk] in
theorem scalar_pos : 0 < R.scalar dk dg := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : IsHaarMeasure (dg.map D.split.symm) := D.toANCoordinates.haar dg
  have : IsHaarMeasure R.haar := R.isHaar
  exact NNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure _ _)

def scale : ℝ := R.scalar dk dg * (horizontalFactor * sourceFactor)

omit [CompactSpace K] [IsProbabilityMeasure dk] in
theorem scale_pos : 0 < R.scale dk dg :=
  mul_pos (R.scalar_pos dk dg) (mul_pos horizontal_pos sourceFactor_pos)

theorem push_AN (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F (R.radial g) ∂dg) =
      ENNReal.ofReal (R.scalar dk dg) * ∫⁻ p, F (rangeAN p) ∂rootMeasure := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let μ := dg.map D.split.symm
  have : IsHaarMeasure μ := D.toANCoordinates.haar dg
  have : IsHaarMeasure R.haar := R.isHaar
  let f (b : B) := F (rangeAN (R.an.symm b))
  have hf : Measurable f := hF.comp (range_cont.comp R.an.symm.continuous).measurable
  have hfm : Measurable (fun p : K × B ↦ f p.2) := hf.comp measurable_snd
  have e : (∫⁻ g, F (R.radial g) ∂dg) = ∫⁻ p : K × B, f p.2 ∂μ := by
    unfold μ
    rw [lintegral_map hfm D.split.symm.continuous.measurable]
    rfl
  rw [e,isMulLeftInvariant_eq_smul μ (dk.prod R.haar),lintegral_smul_measure,
    lintegral_prod _ hfm.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [scalar,ENNReal.ofReal_coe_nnreal,ENNReal.smul_def,smul_eq_mul]
  congr 1
  rw [haar,lintegral_map hf R.an.continuous.measurable]
  simp only [f,Homeomorph.symm_apply_apply]

theorem push (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F (R.radial g) ∂dg) =
      ENNReal.ofReal (R.scale dk dg) *
        ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (sinh t^4*sinh (2*t)) * F t := by
  rw [R.push_AN dk dg F hF,range_push F hF,scale,
    ENNReal.ofReal_mul (R.scalar_pos dk dg).le,mul_assoc]

end BMSZ.Analysis.Principal.Model.Roots
