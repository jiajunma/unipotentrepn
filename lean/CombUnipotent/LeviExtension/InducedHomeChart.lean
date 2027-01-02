import CombUnipotent.LeviExtension.InducedHomeCoordinates
import CombUnipotent.LeviExtension.InducedHomeAssemble
import CombUnipotent.LeviExtension.InducedHomeEnter
import CombUnipotent.LeviExtension.InducedHomeReturn
import CombUnipotent.LeviExtension.InducedHomeRetract
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Every continuous section over the real radical gives the parabolic product chart. -/
theorem levi_home_chart [TopologicalSpace H] [IsTopologicalGroup H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (cw : Continuous w) : ∃ q : L × (X × Z) ≃ₜ P, ∀ x, (q x).val = x.1.val * w x.2 := by
  obtain ⟨r, cr, hread⟩ := levi_home_coordinates l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ hr P hP
  refine levi_home_assemble L P w r cw cr ?_ ?_ ?_
  · exact levi_home_enter l hl C s hc hs hC hS X Z hX hZ ρ L P hL hP w hw
  · exact levi_home_return l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ L P hL hP w hw r hread
  · exact levi_home_retract l C s hs hS X Z hX hZ ρ L P hL w hw r hread

end BMSZ.Theory.LeviExtension
