import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Frame grading transports the quadratic identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y Z : ∀ i, End ℂ (A.row i)) (z : ℂ)
    {U W : Fin l → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (D : ∀ i, End ℂ (U i)) (R N : ∀ i, End ℂ (W i))

/-- Frame grading transports the quadratic identity. -/
theorem pencil_witt_target
    (f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] A.module)
    (hg : ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
      grading A (f ((a, b), w)) = f ((sumMap D b, sumMap D a), sumMap R w)) :
    ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
      Q.S ((f.trans H.e) ((a, b), w)) =
        (f.trans H.e) ((sumMap D b, sumMap D a), sumMap R w) := by
  intro a b w
  simp only [LinearEquiv.trans_apply]
  exact (H.grade (f ((a, b), w))).trans
    (congrArg (fun v => H.e v) (hg a b w))

end BMSZ.Theory.LeviExtension.Effective
