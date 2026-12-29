import CombUnipotent.AC.ReesAxis
import CombUnipotent.AC.OrbitSubquotients
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Natural projections between intervals and closure under images
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {U V W : Submodule A M}

theorem interval_surj (huv : U ≤ V) :
  ∃ f : layer U W →ₗ[A] layer V W, Function.Surjective f := by
  refine ⟨(U.comap W.subtype).liftQ (V.comap W.subtype).mkQ (by rw [Submodule.ker_mkQ]; exact Submodule.comap_mono huv), ?_⟩
  intro y
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (V.comap W.subtype) y
  exact ⟨(U.comap W.subtype).mkQ w, by simp⟩

theorem surjective_member
  {N : Type} [AddCommGroup N] [Module A N] {D : ModuleCat.{0} A → Prop}
  (hd : subquotients D) (f : M →ₗ[A] N) (hf : Function.Surjective f) (h : D (ModuleCat.of A M)) :
  D (ModuleCat.of A N) := by
  apply iso_member hd (f.quotKerEquivOfSurjective hf)
  exact quot_member hd h f.ker

end BMSZ.AC.Rees
