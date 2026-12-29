import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-! # The parameter ideal acts by zero on the unsaturated origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M] (σ : A →+* R) (s t : End A M)

theorem origin_relation (hk : ∀ a : A, σ a = 0 → ∃ b c : A, ∀ x : M, a • x = b • s x + c • t x) :
  ∀ a : A, σ a = 0 → ∀ x : M, a • x ∈ s.range ⊔ t.range := by
  intro a ha x
  obtain ⟨b, c, h⟩ := hk a ha
  exact Submodule.mem_sup.mpr
    ⟨b • s x, s.range.smul_mem b ⟨x, rfl⟩,
      c • t x, t.range.smul_mem c ⟨x, rfl⟩, (h x).symm⟩

theorem layer_relation (U V : Submodule A M) (h : ∀ a : A, σ a = 0 → ∀ x : M, x ∈ V → a • x ∈ U) :
  ∀ a : A, σ a = 0 → ∀ x : V ⧸ U.comap V.subtype, a • x = 0 := by
  intro a ha x
  obtain ⟨y, rfl⟩ := (U.comap V.subtype).mkQ_surjective x
  rw [← map_smul]
  change (Submodule.Quotient.mk (a • y) : V ⧸ U.comap V.subtype) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact h a ha y y.prop

end BMSZ.AC.Rees
