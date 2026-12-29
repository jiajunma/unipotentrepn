import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Set.Finite.List

/-! # Finite dimension from bounded spanning words -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

open Module
open scoped Classical

theorem finite_of_bounded_words {ι V : Type} [Finite ι] [AddCommGroup V] [Module ℂ V]
    (v : List ι → V) (hs : Submodule.span ℂ (Set.range v) = ⊤)
    (N : ℕ) (hN : ∀ l, N < l.length → v l = 0) : FiniteDimensional ℂ V := by
  -- Longer words contribute only zero, so the finite image still spans.
  have htop : Submodule.span ℂ (v '' {l : List ι | l.length ≤ N}) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    by_cases hl : l.length ≤ N
    · exact Submodule.subset_span ⟨l, hl, rfl⟩
    · rw [hN l (Nat.lt_of_not_ge hl)]
      exact Submodule.zero_mem _
  have hi := (List.finite_length_le ι N).image v
  change Module.Finite ℂ V
  constructor
  exact ⟨hi.toFinset, by simpa only [Set.Finite.coe_toFinset] using htop⟩

end BMSZ.Counting.Continuation.AV
