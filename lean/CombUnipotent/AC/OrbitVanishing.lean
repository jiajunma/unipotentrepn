import CombUnipotent.AC.OrbitVanishSub
import CombUnipotent.AC.OrbitVanishQuot
import CombUnipotent.AC.OrbitVanishExtension
import CombUnipotent.AC.OrbitSubquotients

/-! # Modules zero after inverting the functions nonvanishing at a point
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] (J : Submonoid R) {D : ModuleCat.{0} R → Prop}

/-- Each individual vector is killed by a denominator. For point tests,
use functions normalized to have value one at that point. -/
def vanishes (X : ModuleCat.{0} R) : Prop :=
  ∀ x : X, ∃ r ∈ J, r • x = 0

theorem vanishes_parts : subquotients (vanishes J) := by
  constructor
  · intro X Y e hx y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨r, hr, hrx⟩ := hx x
    exact ⟨r, hr, by rw [← map_smul, hrx, map_zero]⟩
  intro X hx U
  exact ⟨vanish_sub J U hx, vanish_quot J U hx⟩

theorem vanishes_extensions : extensionsIn D (vanishes J) := by
  intro X _ U hu hq
  exact vanish_extension J U hu hq

theorem vanishes_zero (X : ModuleCat.{0} R) (hx : Subsingleton X) : vanishes J X :=
  fun _ ↦ ⟨1, J.one_mem, hx.elim _ _⟩

end BMSZ.AC.Orbit
