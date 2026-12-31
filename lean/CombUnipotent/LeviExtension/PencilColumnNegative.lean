import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The zero-level diagonal has the required skew-commutation sign -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V)

/-- The zero-level diagonal has the required skew-commutation sign. -/
theorem pencil_column_negative (ha : A ∈ Q.p) :
    ∀ x, diag Q 0 ((sumMap (fun _ : Fin 1 => A)) x) = -(sumMap (fun _ : Fin 1 => A)) (diag Q 0 x) := by
  intro x
  funext i
  have hi : i = (0 : Fin 1) := by omega
  subst i
  have hsum (y : Fin 1 → V) :
      ((sumMap (fun _ : Fin 1 => A)) y) (0 : Fin 1) = A (y 0) := rfl
  have hdiag (y : Fin 1 → V) :
      (diag Q 0 y) (0 : Fin 1) = Q.S (y 0) := by
    rw [diag_eval, Fin.val_zero, pow_zero, one_smul]
  change (diag Q 0 ((sumMap (fun _ : Fin 1 => A)) x)) (0 : Fin 1) =
    -(((sumMap (fun _ : Fin 1 => A)) (diag Q 0 x)) (0 : Fin 1))
  simpa only [hsum, hdiag] using ha.2 (x 0)

end BMSZ.Theory.LeviExtension.Effective
