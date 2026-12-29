import CombUnipotent.AC.OrbitSubquotients
import CombUnipotent.AC.OrbitElementary

/-! # Subquotients in two support conditions
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}

theorem intersection_parts (hd : subquotients D) (hs : subquotients S) :
  subquotients (fun X ↦ D X ∧ S X) := by
  constructor
  · intro X Y e hx
    exact ⟨hd.1 e hx.1, hs.1 e hx.2⟩
  · intro X hx U
    obtain ⟨hDU, hDQ⟩ := hd.2 X hx.1 U
    obtain ⟨hSU, hSQ⟩ := hs.2 X hx.2 U
    exact ⟨⟨hDU, hSU⟩, ⟨hDQ, hSQ⟩⟩

end BMSZ.AC.Orbit
