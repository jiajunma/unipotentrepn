import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedModulusHaar
import CombUnipotent.LeviExtension.InducedModulusRead
import CombUnipotent.LeviExtension.InducedModulusLayer
import CombUnipotent.LeviExtension.InducedModulusChart
import CombUnipotent.LeviExtension.InducedDeltaChart

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The intrinsic modulus is the forward determinant in skew coordinates. -/
theorem levi_modulus_point (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] (L : Subgroup H) (P : Subgroup H) [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (ht : ∀ p : P, ∃ (k : L) (a : (X × Z)), p = q (k,a) ∧ Continuous (fun t : L => (A t).symm a) ∧ (∀ x : L × (X × Z), p * q x = q (k * x.1, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A x.1).symm a) x.2)) ∧ (∀ x : L × (X × Z), q x * p = q (x.1 * k, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A k).symm x.2) a))) (p : P) : modularCharacter p = leviDetFactor (A (q.symm p).1) := by
  letI : SecondCountableTopology L :=
    inferInstanceAs (SecondCountableTopology ↥(L : Set H))
  letI : SecondCountableTopology P :=
    inferInstanceAs (SecondCountableTopology ↥(P : Set H))
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  letI : SecondCountableTopology Z := radical_subspace_second_countable Z
  letI : (ν.prod ξ).IsAddHaarMeasure := levi_modulus_additive_haar X Z ν ξ
  obtain ⟨k, a, he, hc, hl, hr⟩ := ht p
  rw [levi_modulus_read L P X Z q p k a he]
  exact levi_chart_character μ (ν.prod ξ) q q.continuous.measurable
    (fun a b : X × Z =>
      (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2))
    (fun b => (levi_modulus_layer X Z hp ν ξ b).2)
    (levi_modulus_chart X Z hp ν ξ L P μ q A ht) p k (A k) a hr

end BMSZ.Theory.LeviExtension
