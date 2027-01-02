import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedAxisLift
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

/-- Every diagonal lift has the specified invertible real coordinate transformation. -/
theorem levi_product_fixed (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (L : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (k : ℕ) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (t : L) : ∃ D : (X × Z) ≃ₗ[ℝ] (X × Z), (∀ a : X × Z, (D a).1.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.1.val ∧ (D a).2.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.2.val) ∧ (∀ a : X × Z, t.val * radicalPower w k a * t.val⁻¹ = radicalPower w k (D a)) := by
  obtain ⟨A, hbij, hcoord, hconj⟩ :=
    levi_action_lift l C s hc hs hgs hC hS (ρ t.val)
      ((hL _).mp t.property) X Z hX hZ ρ k hcen he w hw
  refine ⟨LinearEquiv.ofBijective A hbij, ?_, ?_⟩
  · intro a
    exact hcoord a
  · intro a
    exact hconj t.val rfl a

end BMSZ.Theory.LeviExtension
