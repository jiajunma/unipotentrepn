import CombUnipotent.Annihilator.WallCells

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical

/-- The retained sigma indices are exactly those whose cell passes the test. -/
theorem selected_indices_iff {C : Type} (I : C → Type) (B : C → Prop)
    (i : Σ c, I c) : i ∈ Set.range (selectedIndices I B) ↔ B i.1 := by
  constructor
  · rintro ⟨j, rfl⟩
    exact j.1.property
  · intro h
    refine ⟨⟨⟨i.1, h⟩, i.2⟩, ?_⟩
    rfl

end BMSZ.Counting.Continuation.AV
