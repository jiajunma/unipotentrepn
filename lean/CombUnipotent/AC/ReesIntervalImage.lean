import CombUnipotent.AC.ReesAxis
import Mathlib.LinearAlgebra.Isomorphisms

/-! # An interval as a submodule of a larger quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {U V W : Submodule A M}

theorem interval_iso (hvw : V ≤ W) :
  Nonempty (layer U V ≃ₗ[A] ((V.comap W.subtype).map (U.comap W.subtype).mkQ)) := by
  classical
  let f : V →ₗ[A] W ⧸ U.comap W.subtype :=
    (U.comap W.subtype).mkQ.comp (Submodule.inclusion hvw)
  have hincl := Submodule.range_inclusion V W hvw
  have hker : f.ker = U.comap V.subtype := by
    ext x
    rw [LinearMap.mem_ker]
    change (U.comap W.subtype).mkQ (Submodule.inclusion hvw x) = 0 ↔ (x : M) ∈ U
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hrange : f.range =
      (V.comap W.subtype).map (U.comap W.subtype).mkQ := by
    change ((U.comap W.subtype).mkQ.comp
      (Submodule.inclusion hvw)).range = _
    rw [LinearMap.range_comp, hincl]
  have e := f.quotKerEquivRange
  rw [hker, hrange] at e
  exact ⟨e⟩

end BMSZ.AC.Rees
