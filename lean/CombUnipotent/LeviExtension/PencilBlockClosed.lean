import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The iterated preimage intersection gives an X-stable generating submodule contained in H -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The iterated preimage intersection gives an X-stable generating submodule contained in H. -/
theorem pencil_block_closed (H : Submodule ℂ V)
    (ht : ∀ u : U, ∀ k : ℕ, (X ^ k) (e u) ∈ H)
    (hg : ∀ J : Submodule ℂ V, (∀ x ∈ J, X x ∈ J) → (∀ u, e u ∈ J) → J = ⊤) :
    H = ⊤ := by
  let J : Submodule ℂ V := ⨅ k : ℕ, H.comap (X ^ k)
  have hmem (x : V) : x ∈ J ↔ ∀ k : ℕ, (X ^ k) x ∈ H := by
    simp [J]
  have he : ∀ u, e u ∈ J := fun u => (hmem (e u)).mpr (ht u)
  have hX : ∀ x ∈ J, X x ∈ J := by
    intro x hx
    apply (hmem (X x)).mpr
    intro k
    have hk := (hmem x).mp hx (k + 1)
    simpa [pow_succ] using hk
  have hJtop : J = ⊤ := hg J hX he
  have hJH : J ≤ H := by
    intro x hx
    have h0 := (hmem x).mp hx 0
    simpa using h0
  refine le_antisymm le_top ?_
  rw [← hJtop]
  exact hJH

end BMSZ.Theory.LeviExtension.Effective
