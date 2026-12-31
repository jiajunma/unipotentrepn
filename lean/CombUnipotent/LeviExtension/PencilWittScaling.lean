import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Quadratic scalar combinations of pencil terms remain in Q.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y Z : ∀ i, End ℂ (A.row i)) (z : ℂ)

/-- Quadratic scalar combinations of pencil terms remain in Q.p. -/
theorem pencil_witt_scaling (hy : H.e.conj (sumMap Y) ∈ Q.p) (hz : H.e.conj (sumMap Z) ∈ Q.p) :
    H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) ∈ Q.p := by
  exact Q.p.add_mem (Q.p.add_mem H.mem (Q.p.smul_mem z hy)) (Q.p.smul_mem (z ^ 2) hz)

end BMSZ.Theory.LeviExtension.Effective
