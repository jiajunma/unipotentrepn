import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Conjugation commutes with pointwise negation of the family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- Conjugation commutes with pointwise negation of the family. -/
theorem pencil_residual_negative (H : Frame A) (Y : ∀ i, End ℂ (A.row i)) (i : Fin l) : H.e.conj (sumMap (fun i => -Y i)) = -(H.e.conj (sumMap Y)) := by
  have hsum : sumMap (fun k => -Y k) = -(sumMap Y) := by
    apply LinearMap.ext
    intro x
    funext k
    change (-Y k) (x k) = -(Y k (x k))
    rfl
  rw [hsum]
  exact map_neg H.e.conj (sumMap Y)

end BMSZ.Theory.LeviExtension.Effective
