import CombUnipotent.Annihilator.WallUnique

/-! # The unique live label in a dominant Weyl fibre
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots}

/-- Existence and uniqueness on the entire shifted weight space, including
the regular and completely singular fibres. -/
theorem wall_lift (Q : R.Lattice) : WallLift Q := by
  intro lam q hd w
  obtain ⟨v, hv, he⟩ := R.wall_minimum Q lam q w
  exact ⟨v, ⟨hv, he⟩, fun u hu ↦
    R.wall_unique Q lam q hd u v hu.1 hv (hu.2.trans he.symm)⟩

end BMSZ.Counting.Continuation.AV.Standards
