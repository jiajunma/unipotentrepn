import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedModulusHaar
import CombUnipotent.LeviExtension.InducedModulusLaw
import CombUnipotent.LeviExtension.InducedModulusLayer
import CombUnipotent.LeviExtension.InducedModulusShift
import CombUnipotent.LeviExtension.InducedRadicalHaar

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The lifted product measure is Haar before using right invariance. -/
theorem levi_modulus_chart (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] (L : Subgroup H) (P : Subgroup H) [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (ht : ∀ p : P, ∃ (k : L) (a : (X × Z)), p = q (k,a) ∧ Continuous (fun t : L => (A t).symm a) ∧ (∀ x : L × (X × Z), p * q x = q (k * x.1, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A x.1).symm a) x.2)) ∧ (∀ x : L × (X × Z), q x * p = q (x.1 * k, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A k).symm x.2) a))) : (leviChartMeasure μ (ν.prod ξ) q).IsHaarMeasure := by
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  letI : SecondCountableTopology Z := radical_subspace_second_countable Z
  letI : SecondCountableTopology L :=
    inferInstanceAs (SecondCountableTopology ↥(L : Set H))
  letI : SecondCountableTopology P :=
    inferInstanceAs (SecondCountableTopology ↥(P : Set H))
  letI : (ν.prod ξ).IsAddHaarMeasure := levi_modulus_additive_haar X Z ν ξ
  exact levi_chart_haar μ (ν.prod ξ) q
    (fun a b : X × Z =>
      (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2))
    (levi_modulus_law X Z hp)
    (fun a => (levi_modulus_layer X Z hp ν ξ a).1)
    (levi_modulus_shift X Z hp L P q A ht)

end BMSZ.Theory.LeviExtension
