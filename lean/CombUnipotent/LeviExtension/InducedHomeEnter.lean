import CombUnipotent.LeviExtension.InducedLeviConstruct
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- A diagonal factor multiplied by the lifted radical lies in the parabolic subgroup. -/
theorem levi_home_enter (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (g : L) (a : X × Z) : g.val * w a ∈ P := by
  apply (hP _).mpr
  rw [map_mul, hw]
  exact (levi_construct l hl C s hc hs hC hS (ρ g.val)
    ((hL g.val).mp g.property) a.1.val a.2.val
    ((hX _).mp a.1.property) ((hZ _).mp a.2.property)).1

end BMSZ.Theory.LeviExtension
