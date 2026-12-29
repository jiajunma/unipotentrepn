import CombUnipotent.AC.ReesRestriction
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.OrbitStableDomain

/-! # Reading an existing equivariant cycle assignment on operator modules
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Analysis.SectionTen.Moment Orbit

variable {S R Γ L : Type} [CommRing S] [Ring R] [AddCommGroup L] [PartialOrder L]
    (σ : S →+* R) (u : Γ → Rˣ) (C : Associated.{0} S Γ L)
    {X Y : ModuleCat.{0} R}

def validAt (X : ModuleCat.{0} R) : Prop :=
  let := Module.compHom X σ
  C.valid (move u X)

def cycleValue (X : ModuleCat.{0} R) : L :=
  letI := Module.compHom X σ
  C.value (move u X)

/-- Values on a restricted domain are extended by zero so that all
isomorphic operator modules have the same value. -/
def cycleReading (X : ModuleCat.{0} R) : L :=
  if validAt σ u C X then cycleValue σ u C X else 0

theorem cycle_value (h : validAt σ u C X) :
    cycleReading σ u C X = cycleValue σ u C X := ite_eq_left h

variable [IsOrderedAddMonoid L]

theorem cycle_equiv (e : X ≃ₗ[R] Y) (h : validAt σ u C X) :
    validAt σ u C Y ∧ cycleValue σ u C X = cycleValue σ u C Y := by
  let := Module.compHom X σ
  let := Module.compHom Y σ
  exact Mixed.value_equiv (E := C) (v := move u X) (w := move u Y) h
    (forgetIso σ e) (move_map u e.toLinearMap)

theorem cycle_iso : respectsIso (cycleReading σ u C) := by
  intro X Y e
  by_cases hx : validAt σ u C X
  · obtain ⟨hy,h⟩ := cycle_equiv σ u C e hx
    rwa [cycle_value σ u C hx,cycle_value σ u C hy]
  · have hy : ¬validAt σ u C Y := fun h ↦ hx (cycle_equiv σ u C e.symm h).1
    simp [cycleReading,hx,hy]

end BMSZ.AC.Rees
