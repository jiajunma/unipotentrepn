import CombUnipotent.Analysis.PrincipalWittHaar

/-!
# Pushing arbitrary Haar measure to the one-dimensional chamber
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane.Data
open MeasureTheory MeasureTheory.Measure Real Set Polar BMSZ.Analysis.Positive
open scoped ENNReal

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} (D : Data B K d)
    [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

def scalar : ℝ := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : IsHaarMeasure (dg.map D.iwasawa.split.symm) := D.iwasawa.haar dg
  exact ↑(haarScalarFactor (dg.map D.iwasawa.split.symm) (dk.prod D.db))

omit [CompactSpace K] [IsProbabilityMeasure dk] in
theorem scalar_pos : 0 < D.scalar dk dg := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : IsHaarMeasure (dg.map D.iwasawa.split.symm) := D.iwasawa.haar dg
  exact NNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure _ _)

def scale : ℝ := D.scalar dk dg * factor d

omit [CompactSpace K] [IsProbabilityMeasure dk] in
theorem scale_pos : 0 < D.scale dk dg := mul_pos (D.scalar_pos dk dg) (factor_pos _)

theorem push_AN (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F (D.radial g) ∂dg) =
      ENNReal.ofReal (D.scalar dk dg) *
        ∫⁻ t : ℝ, ∫⁻ z : Coord d, F (distance t z) := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let μ := dg.map D.iwasawa.split.symm
  have : IsHaarMeasure μ := D.iwasawa.haar dg
  let f (b : B) := F (D.radial b)
  have hf : Measurable f := hF.comp (D.radial_cont.comp continuous_subtypeVal).measurable
  have hfm : Measurable (fun p : K × B ↦ f p.2) := hf.comp measurable_snd
  have e : (∫⁻ g, F (D.radial g) ∂dg) = ∫⁻ p : K × B, f p.2 ∂μ := by
    unfold μ
    rw [lintegral_map hfm D.iwasawa.split.symm.continuous.measurable]
    apply lintegral_congr
    intro g
    change F (D.radial g) = F (D.radial (D.iwasawa.β g))
    rw [radial, radial, D.height]
  rw [e,isMulLeftInvariant_eq_smul μ (dk.prod D.db),lintegral_smul_measure,
    lintegral_prod _ hfm.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [scalar,ENNReal.ofReal_coe_nnreal,ENNReal.smul_def,smul_eq_mul]
  congr 1
  rw [db,lintegral_map hf D.chart.continuous.measurable]
  change (∫⁻ p : Chart d, F (distance (D.coord (D.param p)).1 (D.coord (D.param p)).2)
    ∂((volume : Measure ℝ).prod (volume : Measure (Coord d)))) = _
  simp_rw [D.coord_param]
  exact lintegral_prod _ (hF.comp distance_cont.measurable).aemeasurable

theorem push (hd : d = 1 ∨ d = 3) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F (D.radial g) ∂dg) = ENNReal.ofReal (D.scale dk dg) *
      ∫⁻ r in Ici (0:ℝ), ENNReal.ofReal (sinh (2*r)^d) * F r := by
  rw [D.push_AN dk dg F hF,formula hd F hF,scale,
    ENNReal.ofReal_mul (D.scalar_pos dk dg).le,mul_assoc]

end BMSZ.Analysis.Principal.Model.Plane.Data
