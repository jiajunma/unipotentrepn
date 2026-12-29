import CombUnipotent.AC.ReesMembership
import CombUnipotent.AC.ReesComparison

/-! # Special fibre of a stable submodule
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)

theorem layer_restriction (h : ∀ x ∈ I, f x ∈ I) :
  Nonempty ((I ⧸ (f.restrict (p := I) h).range) ≃ₗ[A] layer (I.map f) I) := by
  have hrange : (f.restrict (p := I) h).range =
      (I.map f).comap I.subtype := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      change (x : M) ∈ I.map f
      refine ⟨(y : M), y.property, ?_⟩
      change f (y : M) = (x : M)
      simpa using congrArg (fun z : I => (z : M)) hy
    · intro hx
      change (x : M) ∈ I.map f at hx
      obtain ⟨y, hy, hyx⟩ := hx
      refine ⟨(⟨y, hy⟩ : I), ?_⟩
      apply Subtype.ext
      change f y = (x : M)
      exact hyx
  refine ⟨?_⟩
  unfold layer
  rw [← hrange]

end BMSZ.AC.Rees
