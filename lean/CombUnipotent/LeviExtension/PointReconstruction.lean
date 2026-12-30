import CombUnipotent.LeviExtension.SymbolPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Recovering membership from the blocks -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns MvPolynomial

/-- The vector is a finite sum of the lifted projected rows. -/
theorem point_reconstruction {Y : Type} [AddCommGroup Y] [Module Plane Y]
    {J : Type} {ι : J → Type}
    (π : ∀ j, Y →ₗ[Plane] (ι j → Plane)) (b : ∀ j, (ι j → Plane) →ₗ[Plane] Y)
    (hS : ∀ y : Y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (y : Y) (h : ∀ j, b j (π j y) ∈ pointRelations Y) :
  y ∈ pointRelations Y := by
  obtain ⟨S, e⟩ := hS y
  rw [← e]
  exact (pointRelations Y).sum_mem fun j _ => h j

end BMSZ.Theory.LeviExtension.CompactLift
