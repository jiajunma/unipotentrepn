import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A basis extracted from a spanning family with a specified nonzero member -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

open Module
open scoped Classical

theorem basis_with_generator {ι V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (v : ι → V) (i₀ : ι) (hn : v i₀ ≠ 0)
    (hs : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ V) (p : Fin n → ι) (j : Fin n),
      Function.Injective p ∧ p j = i₀ ∧ ∀ i, b i = v (p i) := by
  -- Start with the prescribed nonzero generator.
  have h₀ : LinearIndepOn ℂ v ({i₀} : Set ι) := by
    change LinearIndependent ℂ (fun i : ({i₀} : Set ι) => v i.val)
    rw [linearIndependent_unique_iff]
    have he : (default : ({i₀} : Set ι)).val = i₀ :=
      Set.mem_singleton_iff.mp (default : ({i₀} : Set ι)).property
    simpa only [he] using hn
  obtain ⟨s, _, hsub, hspan, hli⟩ :=
    exists_linearIndepOn_extension h₀ (Set.subset_univ _)
  have hi₀ : i₀ ∈ s := hsub (Set.mem_singleton i₀)
  -- The extended family spans because it contains the original family in its span.
  have hrange : Set.range (fun i : s => v i.val) = v '' s := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (fun i : s => v i.val)) := by
    rw [hrange, ← hs]
    apply Submodule.span_le.mpr
    simpa only [Set.image_univ] using hspan
  change LinearIndependent ℂ (fun i : s => v i.val) at hli
  let b : Basis s ℂ V := Basis.mk hli htop
  -- Reindex the finite basis and transport the distinguished index along the equivalence.
  letI : Finite s := hli.finite
  letI : Fintype s := Fintype.ofFinite s
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, b.reindex e, fun i => (e.symm i).val,
    e ⟨i₀, hi₀⟩, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · simp
  · intro i
    rw [Basis.reindex_apply]
    simp [b]

end BMSZ.Counting.Continuation.AV

end
