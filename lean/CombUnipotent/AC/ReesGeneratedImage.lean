import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Generation after a surjective algebra map
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem generate_image {k A R : Type} [Field k] [Ring A] [Algebra k A] [Ring R] [Algebra k R]
    (σ : A →ₐ[k] R)
    (hs : Function.Surjective σ)
    (S : Set A)
    (T : Set R)
    (h : Algebra.adjoin k S = ⊤)
    (he : ∀ x ∈ S, σ x ∈ Algebra.adjoin k T) :
  Algebra.adjoin k T = ⊤ := by
  apply top_unique
  intro r hr
  obtain ⟨x, rfl⟩ := hs r
  clear hr
  have hx : x ∈ Algebra.adjoin k S := by
    rw [h]
    simp
  induction hx using Algebra.adjoin_induction with
  | mem x hxs => exact he x hxs
  | algebraMap r => simpa using (Algebra.adjoin k T).algebraMap_mem r
  | add =>
      rw [map_add]
      exact (Algebra.adjoin k T).add_mem (by assumption) (by assumption)
  | mul =>
      rw [map_mul]
      exact (Algebra.adjoin k T).mul_mem (by assumption) (by assumption)

end BMSZ.AC.Rees
