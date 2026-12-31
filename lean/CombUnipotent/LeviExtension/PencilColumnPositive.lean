import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The degree-zero diagonal column identity follows by pointwise evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The degree-zero diagonal column identity follows by pointwise evaluation. -/
theorem pencil_column_positive (F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin 1 → V)) (he : ∀ a b w (j : Fin 1), F ((a,b),w) j = f (a 0,b 0)) (hs : ∀ a b : ℂ, Q.S (f (a,b)) = f (b,a)) : ∀ a b w, diag Q 0 (F ((a,b),w)) = F ((b,a),pencilColumnSign Q 0 w) := by
  intro a b w
  funext j
  have hj : j = (0 : Fin 1) := by omega
  subst j
  have hdiag : (diag Q 0 (F ((a, b), w))) 0 = Q.S (F ((a, b), w) 0) := by
    change ((-1 : ℂ) ^ ((0 : Fin 1).val)) • Q.S (F ((a, b), w) 0) = _
    simp
  rw [hdiag, he a b w 0, hs (a 0) (b 0)]
  exact (he b a (pencilColumnSign Q 0 w) 0).symm

end BMSZ.Theory.LeviExtension.Effective
