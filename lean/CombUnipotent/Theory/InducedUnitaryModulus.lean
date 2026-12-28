import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.Theory.WavefrontGermFlagMeasure

/-! # Identifying the scalar on the parabolic with its Haar modular character -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory
open scoped Classical

open Analysis.OpenCell.Compact WavefrontRow.Incidence.Germs
open scoped NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {P K : Subgroup G}

theorem scalar_unique (μ : Measure G) [μ.IsHaarMeasure] (x : G) (c : ℝ≥0)
    (e : μ.map (fun g ↦ g*x) = c • μ) : c = Measure.modularCharacter x := by
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul] at e
  obtain ⟨s,hs,h⟩ := exists_compact_mem_nhds (1 : G)
  apply ENNReal.coe_injective
  apply (ENNReal.mul_left_inj (μ.measure_pos_of_mem_nhds h).ne' hs.measure_lt_top.ne).mp
  exact congrArg (fun ν : Measure G ↦ ν s) e.symm

omit [LocallyCompactSpace G] in
theorem modulus_eq [LocallyCompactSpace P] {δ : G → ℝ≥0}
    {dp : Measure P} [dp.IsHaarMeasure] (hm : Iwasawa.Modulus δ dp) (a : P) :
    δ a.val = Measure.modularCharacter a := by
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set G))
  apply scalar_unique dp
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_mul_const a),lintegral_smul_measure]
  exact hm a f hf

end BMSZ.Theory.InducedUnitary
