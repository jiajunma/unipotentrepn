import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The column span lies in the given sector. -/
theorem span_inside (ks : L → List Γ) (s : Set Γ)
    (hk : ∀ i a, a ∈ ks i → a ∈ s) :
    columnSpan ks ≤ basal (irrBasis Γ) s := by
  rw [columnSpan]
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, rfl⟩
  exact classOf_mem _ _ (fun a ha ↦ Wall.basic (irrBasis Γ) (hk i a ha))

end BMSZ.Counting.Continuation.AV.Packet
