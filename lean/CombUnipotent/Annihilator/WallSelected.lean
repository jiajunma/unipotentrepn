import CombUnipotent.Annihilator.WallCells

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical

/-- A basis vector belongs to the selected span exactly when its cell was selected. -/
theorem basis_mem_cellSpan {C V : Type} [AddCommGroup V] [Module ℂ V] {I : C → Type}
    (b : Basis (Σ c, I c) ℂ V) (B : C → Prop) (i : Σ c, I c) :
    b i ∈ cellSpan b B ↔ B i.1 := by
  rw [cellSpan]
  constructor
  · intro h
    rw [in_basal] at h
    obtain ⟨j, hj⟩ := h i (by simp)
    have hfirst := congrArg (fun z => z.1) hj
    change j.1.val = i.1 at hfirst
    rw [← hfirst]
    exact j.1.property
  · intro hB
    apply basic b
    refine ⟨⟨⟨i.1, hB⟩, i.2⟩, ?_⟩
    rfl

end BMSZ.Counting.Continuation.AV
