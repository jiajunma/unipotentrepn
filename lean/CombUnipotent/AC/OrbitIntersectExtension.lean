import CombUnipotent.AC.OrbitSubquotients
import CombUnipotent.AC.OrbitElementary

/-! # Extensions in the ambient class
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}

theorem intersection_extensions (he : extensionsIn D S) :
  extensionsIn D (fun X ↦ D X ∧ S X) := by
  intro X hx U hu hq
  exact ⟨hx, he X hx U hu.2 hq.2⟩

end BMSZ.AC.Orbit
