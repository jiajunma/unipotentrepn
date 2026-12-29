import CombUnipotent.AC.OrbitReading

/-! # Subquotients simple along an open orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R]

/-- A nonzero object on the open set with no subobject and quotient
simultaneously nonzero there. -/
def elementary (S : ModuleCat.{0} R → Prop) (X : ModuleCat.{0} R) : Prop :=
  ¬ S X ∧ ∀ U : Submodule R X, S (ModuleCat.of R U) ∨ S (ModuleCat.of R (X ⧸ U))

end BMSZ.AC.Orbit
