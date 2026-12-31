import CombUnipotent.LeviExtension.PencilWittEvaluation
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Transport the pencil evaluation identity through f and H.e -/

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

/-- Transport the pencil evaluation identity through f and H.e. -/
theorem pencil_witt_source
    (f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] A.module)
    (hp : ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
      sumMap (fun i => (shift i.val : End ℂ (A.row i)) + z • Y i + z ^ 2 • Z i) (f ((a, b), w)) =
        f ((z • a, (-z) • b), sumMap N w)) :
    ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
      (H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) : End ℂ V)
          ((f.trans H.e) ((a, b), w)) =
        (f.trans H.e) ((z • a, (-z) • b), sumMap N w) := by
  intro a b w
  simp only [LinearEquiv.trans_apply]
  rw [pencil_witt_evaluation H Y Z z]
  exact congrArg (fun u => H.e u) (hp a b w)

end BMSZ.Theory.LeviExtension.Effective
