import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedModulusPoint
import CombUnipotent.LeviExtension.InducedDeltaHalf
import CombUnipotent.LeviExtension.InducedDeltaSquare

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The positive half factor is the square root of the intrinsic modulus. -/
theorem levi_modulus_half (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] (L : Subgroup H) (P : Subgroup H) [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (ht : ∀ p : P, ∃ (k : L) (a : (X × Z)), p = q (k,a) ∧ Continuous (fun t : L => (A t).symm a) ∧ (∀ x : L × (X × Z), p * q x = q (k * x.1, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A x.1).symm a) x.2)) ∧ (∀ x : L × (X × Z), q x * p = q (x.1 * k, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A k).symm x.2) a))) (p : P) : Real.sqrt (modularCharacter p : ℝ) = leviHalfFactor (A (q.symm p).1) ∧ 0 < leviHalfFactor (A (q.symm p).1) ∧ leviHalfFactor (A (q.symm p).1) * leviHalfFactor (A (q.symm p).1) = |LinearMap.det (A (q.symm p).1).toLinearMap| := by
  rw [levi_modulus_point X Z hp ν ξ L P μ q A ht p]
  exact ⟨rfl, levi_half_pos (A (q.symm p).1), levi_half_square (A (q.symm p).1)⟩

end BMSZ.Theory.LeviExtension
