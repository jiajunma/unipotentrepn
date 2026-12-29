import CombUnipotent.AC.ReesExactAtZero
import CombUnipotent.AC.OrbitClosedClass
import CombUnipotent.AC.OrbitImage

/-! # Pulling additive readings back to the origin category
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A R : Type} [Ring A] [Ring R] (σ : A →+* R) (hs : Function.Surjective σ)
    {X Y : ModuleCat.{0} A} {D : ModuleCat.{0} R → Prop}

variable {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}

def valueAtZero (v : ModuleCat.{0} R → G) (X : ModuleCat.{0} A) : G :=
  if h : killed σ X then v (atZero σ hs X h) else 0

theorem value_eq (hx : killed σ X) : valueAtZero σ hs v X = v (atZero σ hs X hx) :=
  dite_eq_left hx

theorem additive_zero (h : additive D v) : additive (overZero σ hs D) (valueAtZero σ hs v) := by
  constructor
  · intro X Y e
    by_cases hx : killed σ X
    · have hy := (killed_parts σ).1 (X := X) (Y := Y) e hx
      rw [value_eq σ hs hx, value_eq σ hs hy]
      exact h.1 (isoAtZero σ hs hx hy e)
    · have hy : ¬killed σ Y := fun k ↦ hx ((killed_parts σ).1 (X := Y) (Y := X) e.symm k)
      simp [valueAtZero, hx, hy]
  · rintro X ⟨hx,hd⟩ U
    obtain ⟨hu,hq⟩ := (killed_parts σ).2 X hx U
    obtain ⟨V,⟨i⟩,⟨q⟩⟩ := exact_at_zero σ hs hx U hu hq
    rw [value_eq σ hs hx, value_eq σ hs hu, value_eq σ hs hq]
    exact (h.2 _ hd V).trans (congrArg₂ (· + ·) (h.1 (X := atZero σ hs _ hu) (Y := ModuleCat.of R V) i).symm (h.1 (X := ModuleCat.of R (atZero σ hs X hx ⧸ V)) (Y := atZero σ hs _ hq) q))

universe w

theorem same_at_zero (hx : killed σ X) (hy : killed σ Y)
    (h : sameClass.{w} (overZero σ hs D) X Y) :
    sameClass.{w} D (atZero σ hs X hx) (atZero σ hs Y hy) := by
  intro G _ v hv
  simpa only [value_eq σ hs hx, value_eq σ hs hy] using
    h G _ (additive_zero σ hs hv)

end BMSZ.AC.Rees
