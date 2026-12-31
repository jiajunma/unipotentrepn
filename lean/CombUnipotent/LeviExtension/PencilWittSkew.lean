import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Pointwise skew-adjointness sums to skew-symmetry on the family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Z : ∀ i, End ℂ (A.row i))

/-- Pointwise skew-adjointness sums to skew-symmetry on the family. -/
theorem pencil_witt_skew (hb : ∀ i, Z i ∈ (A.family.D i).g) (v w : A.module) :
    A.family.space.B (sumMap Z v) w + A.family.space.B v (sumMap Z w) = 0 := by
  rw [A.family.form (sumMap Z v) w, A.family.form v (sumMap Z w),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  change (A.family.D i).B (Z i (v i)) (w i) +
    (A.family.D i).B (v i) (Z i (w i)) = 0
  exact hb i (v i) (w i)

end BMSZ.Theory.LeviExtension.Effective
