import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductFixed
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Choose the actions on all diagonal lifts without a continuous section. -/
theorem levi_product_family
    (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (hc : C 1 = 1) (hs : s 1 = 1)
    (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x))
    (hC : ∀ a b, C (a * b) = C a * C b)
    (hS : ∀ a b, s (a * b) = s b * s a)
    (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x)
    (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x)
    (ρ : H →* (Matrix κ κ ℂ)) (L : Subgroup H)
    (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g))
    (k : ℕ) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g)
    (he : ∀ z, ρ z = 1 → z ^ k = 1)
    (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) :
    ∃ A : L → (X × Z) ≃ₗ[ℝ] (X × Z),
      (∀ t : L, ∀ a : X × Z,
        (A t a).1.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.1.val ∧
          (A t a).2.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.2.val) ∧
        (∀ t : L, ∀ a : X × Z,
          t.val * radicalPower w k a * t.val⁻¹ = radicalPower w k (A t a)) := by
  classical
  choose D hD using fun t : L =>
    levi_product_fixed l C s hc hs hgs hC hS X Z hX hZ ρ L hL k hcen he w hw t
  exact ⟨D, fun t a => (hD t).1 a, fun t a => (hD t).2 a⟩

end BMSZ.Theory.LeviExtension
