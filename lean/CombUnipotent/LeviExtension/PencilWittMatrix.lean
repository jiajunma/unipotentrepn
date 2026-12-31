import CombUnipotent.LeviExtension.PencilWittSum
import CombUnipotent.LeviExtension.PencilWittSource
import CombUnipotent.LeviExtension.PencilWittTarget
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The row equivalences combine and transport to V -/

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

/-- The row equivalences combine and transport to V. -/
theorem pencil_witt_matrix
    (h : ∀ i, ∃ F : ((U i × U i) × W i) ≃ₗ[ℂ] A.row i,
      (∀ (a b : U i) (w : W i),
        (shift i.val + z • Y i + z ^ 2 • Z i : End ℂ (A.row i)) (F ((a,b),w)) =
          F ((z • a,(-z) • b),N i w)) ∧
        ∀ (a b : U i) (w : W i),
          diag (A.M i).space i.val (F ((a,b),w)) = F ((D i b,D i a),R i w)) :
    ∃ f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] V,
      (∀ (a b : ∀ i, U i) (w : ∀ i, W i),
        (H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) : End ℂ V)
          (f ((a,b),w)) = f ((z • a,(-z) • b),sumMap N w)) ∧
        ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
          Q.S (f ((a,b),w)) = f ((sumMap D b,sumMap D a),sumMap R w) := by
  classical
  obtain ⟨f, hp, hg⟩ :=
    pencil_witt_sum
      (fun i => (shift i.val : End ℂ (A.row i)) + z • Y i + z ^ 2 • Z i)
      (fun i => diag (A.M i).space i.val)
      D R N z h
  refine ⟨f.trans H.e, ?_, ?_⟩
  · apply pencil_witt_source H Y Z z N f
    intro a b w
    simpa using hp a b w
  · apply pencil_witt_target H D R f
    intro a b w
    simpa [grading] using hg a b w

end BMSZ.Theory.LeviExtension.Effective
