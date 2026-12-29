import CombUnipotent.AC.ReesKernel

/-! # Specializing an embedded submodule
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))

include h in
theorem special_range_iso (hi : Function.Injective i) :
  Nonempty ((M ⧸ f.range) ≃ₗ[A] layer (i.range.map g) i.range) := by
  have hreach : Function.Surjective i.rangeRestrict := by
    intro y
    obtain ⟨x,hx⟩ := y.prop
    exact ⟨x,Subtype.ext hx⟩
  refine quotient_iso f.range.mkQ
    (((i.range.map g).comap i.range.subtype).mkQ.comp i.rangeRestrict)
    (Submodule.mkQ_surjective _)
    ((Submodule.mkQ_surjective _).comp hreach) ?_
  intro x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change x ∈ f.range ↔ i x ∈ i.range.map g
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨i y, ⟨y, rfl⟩, (h y).symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    exact ⟨y, hi ((h y).trans hy)⟩

end BMSZ.AC.Rees
