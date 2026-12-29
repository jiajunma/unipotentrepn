import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite generation of sections with bounded coefficient space
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical

variable {k P : Type} [Field k] [CommRing P] [Algebra k P]
    {E : Type} [AddCommGroup E] [Module k E]

theorem tensor_bound (U : Submodule k E) [FiniteDimensional k U] :
  ∃ S : Submodule P (P ⊗[k] E), S.FG ∧ ∀ x ∈ U, (1 : P) ⊗ₜ[k] x ∈ S := by
  have hfg : (⊤ : Submodule k U).FG := Module.Finite.fg_top
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hfg
  let f : U →ₗ[k] P ⊗[k] E :=
    (TensorProduct.mk k P E (1 : P)).comp U.subtype
  let S := Submodule.span P (f '' s)
  refine ⟨S, Submodule.fg_def.mpr ⟨f '' s, hs.image f, rfl⟩, ?_⟩
  intro x hx
  have hle : Submodule.span k s ≤ (S.restrictScalars k).comap f := by
    apply Submodule.span_le.mpr
    intro y hy
    change f y ∈ S
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hmem : (⟨x, hx⟩ : U) ∈ Submodule.span k s := by
    rw [hspan]
    exact Submodule.mem_top
  exact hle hmem

end BMSZ.AC.Rees
