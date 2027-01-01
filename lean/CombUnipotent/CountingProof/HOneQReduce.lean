import CombUnipotent.CountingProof.HeckeComponent

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Removing indices outside a component. -/
theorem component_sum [Fintype I] (F : I → ℂ) (h : ∀ i, i ∉ Wall.cell ρ d o → F i = 0) : (∑ i : Component ρ d o, F i.val) = ∑ i : I, F i := by
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ Wall.cell ρ d o) F
  have hzero : (∑ i : {i : I // ¬ i ∈ Wall.cell ρ d o}, F i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact h i.val i.property
  rw [hzero, add_zero] at hsum
  exact hsum

end BMSZ.Counting.Hecke
