import CombUnipotent.Annihilator.DescentIndependent
import CombUnipotent.Annihilator.DescentSpan
import CombUnipotent.Annihilator.DescentSkew
import CombUnipotent.Annihilator.DescentLive
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The sign rule from the surviving columns for paired standard rows
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Jantzen
open Module
open scoped Classical

variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] (b : Basis ι k V) (r : ι → ι) (S : Set ι) [Finite ι] [CharZero k]
    (c : Basis ι k V) (T : V →ₗ[k] V)
    (hT : ∀ i, T (b i) = b (r i)) (hrr : ∀ i, r (r i) = i)
    (hr : ∀ i ∈ S, r i ∉ S)
    (hv : ∀ j, j ∉ S → ∀ i, c.coord j (b i) = c.coord j (b (r i)))

include hT hrr hr hv in
/-- When the involution takes each omitted label into the surviving
set, the paired row differences account for every omitted basis vector. -/
theorem paired_criterion (i : ι) : T (c i) = -c i ↔ i ∈ S := by
  constructor
  · intro he
    by_contra hi
    exact live_not_skew b r S c T hT i hi hv he
  intro hi
  letI := Fintype.ofFinite ι
  letI := Module.Finite.of_basis b
  have he : Submodule.span k (Set.range fun j : S ↦ b j.val - b (r j.val)) =
      Submodule.span k (Set.range fun j : S ↦ c j.val) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact column_span b r S c hv j.val
    exact (finrank_span_eq_card (pair_independent b r S hr)).trans
      (finrank_span_eq_card (c.linearIndependent.comp
        (fun j : S ↦ j.val) Subtype.val_injective)).symm
  apply skew_span b r S T hT hrr
  rw [he]
  exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

end BMSZ.Counting.Continuation.AV.Jantzen
