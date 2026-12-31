import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallIndex

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical

/-- A diagonal coordinate test identifies a subspace with the span of the allowed cells. -/
theorem eq_cellSpan {C V : Type} [AddCommGroup V] [Module ℂ V] {I : C → Type}
    (b : Basis (Σ c, I c) ℂ V) (B : C → Prop) (W : Submodule ℂ V)
    (h : ∀ x, x ∈ W ↔ ∀ i, b.repr x i ≠ 0 → B i.1) :
    W = cellSpan b B := by
  ext x
  rw [h x]
  simp only [cellSpan, in_basal, selected_indices_iff]

end BMSZ.Counting.Continuation.AV
