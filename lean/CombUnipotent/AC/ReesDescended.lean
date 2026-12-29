import CombUnipotent.AC.ReesReadingAtZero
import CombUnipotent.AC.ReesFibreClass

/-! # Equality of the saturated classes for the specialized operator algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

universe w

open Orbit

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]
    (σ : A →+* R) (hs : Function.Surjective σ)
    (s t : End A M) (h : Commute s t) [IsNoetherian A M]
    (hi : Function.Injective s) (hj : Function.Injective t)

include hi hj in
theorem descended_classes {D : ModuleCat.{0} R → Prop}
    (hd : subquotients D) (hc : common s t (overZero σ hs D)) :
    ∃ (hx : killed σ (finalFibre s t h)) (hy : killed σ (finalFibre t s h.symm)),
      D (atZero σ hs _ hx) ∧ D (atZero σ hs _ hy) ∧
      sameClass.{w} D (atZero σ hs _ hx) (atZero σ hs _ hy) := by
  obtain ⟨⟨hx,x⟩,⟨hy,y⟩,e⟩ := same_fibre_class.{w} s t h hi hj (over_zero_parts σ hs hd) hc
  exact ⟨hx,hy,x,y,same_at_zero σ hs hx hy e⟩

end BMSZ.AC.Rees
