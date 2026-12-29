import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Commutator relations in the special fibre
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem commuting_residues {k A B I : Type} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (σ : A →ₐ[k] B)
    (a : A)
    (ha : σ a = 0)
    (d : I → A)
    (h : ∀ i j, ∃ z : A, d i * d j - d j * d i = a * z) :
  ∀ i j, Commute (σ (d i)) (σ (d j)) := by
  intro i j
  obtain ⟨z, hz⟩ := h i j
  change σ (d i) * σ (d j) = σ (d j) * σ (d i)
  apply sub_eq_zero.mp
  rw [← map_mul, ← map_mul, ← map_sub, hz, map_mul, ha, zero_mul]

end BMSZ.AC.Rees
