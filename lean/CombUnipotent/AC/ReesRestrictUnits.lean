import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Finiteness.Basic

/-! # Lifting every element of the compact cover into the operator subalgebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k A : Type} [Field k] [Ring A] [Algebra k A] (S : Subalgebra k A)

theorem restricted_units {G : Type} [Group G] (v : G →* Aˣ) (h : ∀ g, (v g : A) ∈ S) :
  ∃ u : G →* Sˣ, ∀ g, S.val (u g : S) = (v g : A) := by
  refine ⟨{
    toFun := fun g =>
      { val := (⟨(v g : A), h g⟩ : S)
        inv := (⟨(v (g⁻¹) : A), h (g⁻¹)⟩ : S)
        val_inv := by
          apply Subtype.ext
          change (v g : A) * (v (g⁻¹) : A) = 1
          rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        inv_val := by
          apply Subtype.ext
          change (v (g⁻¹) : A) * (v g : A) = 1
          rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one] }
    map_one' := by
      apply Units.ext
      apply Subtype.ext
      exact congrArg (fun x : Aˣ => (x : A)) (map_one v)
    map_mul' := by
      intro a b
      apply Units.ext
      apply Subtype.ext
      exact congrArg (fun x : Aˣ => (x : A)) (map_mul v a b) }, fun g => rfl⟩

end BMSZ.AC.Rees
