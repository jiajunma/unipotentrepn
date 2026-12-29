import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-! # Vanishing on surviving columns gives the required span
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Jantzen
open Module
open scoped Classical

variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] (b : Basis ι k V) (r : ι → ι) (S : Set ι)

theorem column_span (c : Basis ι k V) (hv : ∀ j, j ∉ S → ∀ i, c.coord j (b i) = c.coord j (b (r i))) (i : ι) :
  b i - b (r i) ∈ Submodule.span k (Set.range fun j : S ↦ c j.val) := by
  have hrange : Set.range (fun j : S ↦ c j.val) = c '' S := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, rfl⟩
    · rintro ⟨j, hjS, rfl⟩
      exact ⟨⟨j, hjS⟩, rfl⟩
  rw [hrange]
  apply c.mem_span_image.mpr
  intro j hj
  by_contra hjS
  have hzero : c.coord j (b i - b (r i)) = 0 := by
    rw [map_sub, hv j hjS i, sub_self]
  exact (Finsupp.mem_support_iff.mp hj) hzero

end BMSZ.Counting.Continuation.AV.Jantzen
