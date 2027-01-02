import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The chosen base element belongs to the two-sided span. -/
theorem rank_span_anchor (c : I → MonoidAlgebra ℂ G) (b : I) (W : Submodule ℂ (MonoidAlgebra ℂ G)) (K : Submodule ℂ (MonoidAlgebra ℂ G)) (hw : W = Submodule.span ℂ (Set.range c) ⊔ K) : c b ∈ W := by
  rw [hw]
  have hc : c b ∈ Submodule.span ℂ (Set.range c) :=
    Submodule.subset_span ⟨b, rfl⟩
  exact (show Submodule.span ℂ (Set.range c) ≤
      Submodule.span ℂ (Set.range c) ⊔ K from le_sup_left) hc

end BMSZ.Counting.JInduction
