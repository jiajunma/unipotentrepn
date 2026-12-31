import CombUnipotent.Orbit.OrthogonalFamily

/-! # Pointwise component models give the required sumMap intertwining -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i)

/-- Pointwise component models give the required sumMap intertwining. -/
theorem pencil_witt_grading
    (f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] (∀ i, V i))
    (he : ∀ (a b : ∀ i, U i) (w : ∀ i, W i) i, f ((a, b), w) i = F i ((a i, b i), w i))
    (S : ∀ i, End ℂ (V i))
    (D : ∀ i, End ℂ (U i))
    (R : ∀ i, End ℂ (W i))
    (hs : ∀ (i : ι) (a b : U i) (w : W i), S i (F i ((a, b), w)) = F i ((D i b, D i a), R i w)) :
    ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
      sumMap S (f ((a, b), w)) = f ((sumMap D b, sumMap D a), sumMap R w) := by
  intro a b w
  funext i
  rw [sum_apply (X := S) (f ((a, b), w)) i, he a b w i,
    hs i (a i) (b i) (w i),
    ← sum_apply (X := D) b i, ← sum_apply (X := D) a i,
    ← sum_apply (X := R) w i]
  exact (he (sumMap D b) (sumMap D a) (sumMap R w) i).symm

end BMSZ.Theory.LeviExtension.Effective
