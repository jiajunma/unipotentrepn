import CombUnipotent.AC.OrbitSubquotients
import CombUnipotent.AC.OrbitElementary

/-! # Elementary objects in the ambient class
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}

theorem intersection_elementary {Y : ModuleCat.{0} R} (hy : D Y) (ht : elementary (fun X ↦ D X ∧ S X) Y) :
  elementary S Y := by
  constructor
  · intro hSY
    exact ht.1 ⟨hy, hSY⟩
  · intro U
    rcases ht.2 U with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2

end BMSZ.AC.Orbit
