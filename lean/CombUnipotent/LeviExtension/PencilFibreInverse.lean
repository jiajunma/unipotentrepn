import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Pointwise negation commutes with sumMap and conjugation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (δ : Bool)

/-- Pointwise negation commutes with sumMap and conjugation. -/
theorem pencil_fibre_inverse : H.e.conj (sumMap (fun i => -Y i)) = -(H.e.conj (sumMap Y)) := by
  have hsum : sumMap (fun i => -Y i) = -(sumMap Y) := by
    apply LinearMap.ext
    intro x
    change (fun i => (-Y i) (x i)) = (fun i => -((sumMap Y) x i))
    funext i
    rfl
  rw [hsum]
  exact map_neg H.e.conj (sumMap Y)

end BMSZ.Theory.LeviExtension.Effective
