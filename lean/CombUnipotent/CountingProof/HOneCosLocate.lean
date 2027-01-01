import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- There is a unique source coordinate for every translated representative. -/
theorem coset_left_factor (e : C × H ≃ G) (g : G) (a : C) :
    ∃ c : C, ∃ k : H, g⁻¹ * e (a,1) = e (c,k) := by
  obtain ⟨⟨c, k⟩, h⟩ := e.surjective (g⁻¹ * e (a, 1))
  exact ⟨c, k, h.symm⟩

end BMSZ.Counting.Hecke
