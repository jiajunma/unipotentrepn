import CombUnipotent.LeviExtension.PencilColumnSum
import CombUnipotent.LeviExtension.PencilColumnChart
import CombUnipotent.LeviExtension.PencilColumnEquation
import CombUnipotent.LeviExtension.PencilColumnFixed
import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Specialize the transposed pencil chart at n = 0 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Specialize the transposed pencil chart at n = 0. -/
theorem pencil_column_orbit (ha : ∀ a b : ℂ, A (f (a,b)) = f (a,-b)) (hs : ∀ a b : ℂ, Q.S (f (a,b)) = f (b,a)) (z : ℂ) :
    ∃ F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin (0+1) → V),
      (∀ a b w, (shift 0 + z • (-(sumMap (fun _ : Fin 1 => A))) + z ^ 2 • (0 : End ℂ (Fin 1 → V)) : End ℂ (Fin (0+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual 0 w)) ∧
        ∀ a b w, diag Q 0 (F ((a,b),w)) = F ((b,a),pencilColumnSign Q 0 w) := by
  have ha' := pencil_column_equation (A := A) (f := f) (ha := ha)
  have hs' := pencil_column_fixed (Q := Q) (f := f) (hs := hs)
  obtain ⟨F, hF, hG⟩ :=
    pencil_column_chart (Q := Q) (A := -A)
      (f := (LinearEquiv.prodComm ℂ ℂ ℂ).trans f) (ha := ha') (hs := hs') (z := z)
  refine ⟨F, ?_, hG⟩
  intro a b w
  rw [← pencil_column_sum (A := A)]
  exact hF a b w

end BMSZ.Theory.LeviExtension.Effective
