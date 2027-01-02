import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedCoverMatrixProduct
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- The central power lift is multiplicative on the actual skew spaces. -/
theorem levi_product_law (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (ρ : H →* (Matrix κ κ ℂ)) [DiscreteTopology {z : H // ρ z = 1}] (k : ℕ) (hk : 0 < k) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) : ∀ a b, radicalPower w k ((fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) a b) = radicalPower w k a * radicalPower w k b := by
  intro a b
  exact radical_power_chart_product l hl X Z hp
    (fun x => ((hX _).mp x.property).1)
    (fun z => ((hZ _).mp z.property).1)
    ρ k hk hcen he w hw hloc a b

end BMSZ.Theory.LeviExtension
