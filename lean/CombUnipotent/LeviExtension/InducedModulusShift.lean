import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedImageSubspace

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- Left translation has a measurable skew shift. -/
theorem levi_modulus_shift (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] (L : Subgroup H) (P : Subgroup H) [LocallyCompactSpace P] (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (ht : ∀ p : P, ∃ (k : L) (a : (X × Z)), p = q (k,a) ∧ Continuous (fun t : L => (A t).symm a) ∧ (∀ x : L × (X × Z), p * q x = q (k * x.1, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A x.1).symm a) x.2)) ∧ (∀ x : L × (X × Z), q x * p = q (x.1 * k, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A k).symm x.2) a))) : ∀ p : P, ∃ (t : L) (d : L → X × Z), Measurable d ∧ ∀ x : L × (X × Z), p * q x = q (t * x.1, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) (d x.1) x.2) := by
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  letI : SecondCountableTopology Z := radical_subspace_second_countable Z
  letI : SecondCountableTopology L :=
    inferInstanceAs (SecondCountableTopology ↥(L : Set H))
  intro p
  obtain ⟨k, a, hp0, hc, hl, hr⟩ := ht p
  refine ⟨k, fun t : L => (A t).symm a, hc.measurable, ?_⟩
  intro x
  exact hl x

end BMSZ.Theory.LeviExtension
