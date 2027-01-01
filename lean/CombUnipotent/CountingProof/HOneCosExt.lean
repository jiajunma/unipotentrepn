import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Slices determine every function. -/
theorem cosetSlice_ext (e : C × H ≃ G) (u v : G → ℂ) (h : ∀ c, cosetSlice e u c = cosetSlice e v c) : u = v := by
  funext g
  obtain ⟨⟨c, x⟩, rfl⟩ := e.surjective g
  exact congrFun (h c) x

end BMSZ.Counting.Hecke
