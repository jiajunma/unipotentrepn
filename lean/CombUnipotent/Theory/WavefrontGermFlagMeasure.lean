import CombUnipotent.Analysis.OpenCellCompactCanonicalCharacter
import CombUnipotent.Analysis.SphericalVectorModular

/-! # An Iwasawa flag with the modular character of any parabolic Haar measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {P : Subgroup G} {i : K →* G}
    (hp : IsClosed (P : Set G)) (hi : Continuous i)
    (h : ∀ g : G, ∃ p : P, ∃ k : K, g = p.val * i k)
    (dp : Measure P) [dp.IsHaarMeasure]
    (dk : Measure K) [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
    [dk.IsOpenPosMeasure] [IsFiniteMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include hp hi h in
omit [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [SecondCountableTopology K] in
theorem haar_flag :
    ∃ δ : G → ℝ≥0, Iwasawa.Flag P (Iwasawa.project P) i δ ∧ Iwasawa.Modulus δ dp := by
  let : LocallyCompactSpace P := hp.locallyCompactSpace
  let : SecondCountableTopology P :=
    inferInstanceAs (SecondCountableTopology (P : Set G))
  let c : P →* ℂ := {
    toFun p := (Measure.modularCharacter p : ℝ)
    map_one' := by simp
    map_mul' := by intro p q; simp }
  have hc : Continuous c := Complex.continuous_ofReal.comp (ANCoordinates.modular_continuous dp)
  obtain ⟨δ,hδ,e⟩ := Iwasawa.canonical hp hi h hc
  refine ⟨δ,hδ,?_⟩
  intro a F hF
  have ea : δ a.val = Measure.modularCharacterFun a := by
    rw [e]
    apply NNReal.eq
    exact Complex.norm_of_nonneg (NNReal.coe_nonneg _)
  rw [ea,← lintegral_map hF (measurable_mul_const a),
    Measure.map_right_mul_eq_modularCharacterFun_smul,lintegral_smul_measure]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
