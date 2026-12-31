import CombUnipotent.Orbit.OrthogonalFamily

/-! # The pencil–Witt action identity holds pointwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i)

/-- The pencil–Witt action identity holds pointwise. -/
theorem pencil_witt_action
    (f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] (∀ i, V i))
    (he : ∀ (a b : ∀ i, U i) (w : ∀ i, W i) (i : ι),
      f ((a, b), w) i = F i ((a i, b i), w i))
    (X : ∀ i, End ℂ (V i))
    (N : ∀ i, End ℂ (W i))
    (z : ℂ)
    (hx : ∀ (i : ι) (a b : U i) (w : W i),
      X i (F i ((a, b), w)) = F i ((z • a, (-z) • b), N i w)) :
    ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
      sumMap X (f ((a, b), w)) = f ((z • a, (-z) • b), sumMap N w) := by
  intro a b w
  funext i
  change X i (f ((a, b), w) i) = _
  rw [he a b w i, he (z • a) ((-z) • b) (sumMap N w) i]
  exact hx i (a i) (b i) (w i)

end BMSZ.Theory.LeviExtension.Effective
