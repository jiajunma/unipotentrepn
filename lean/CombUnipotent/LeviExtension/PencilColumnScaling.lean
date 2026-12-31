import CombUnipotent.LeviExtension.PencilColumnSingular
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Pencil column scaling is verified pointwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Pencil column scaling is verified pointwise. -/
theorem pencil_column_scaling
    (F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin 1 → V))
    (he : ∀ a b w (j : Fin 1), F ((a, b), w) j = f (a 0, b 0))
    (ha : ∀ a b : ℂ, A (f (a, b)) = f (a, -b))
    (z : ℂ) :
    ∀ (a b : Fin 1 → ℂ) (w : Fin 0 → V),
      (shift 0 + z • (sumMap (fun _ : Fin 1 => A)) + z ^ 2 • (0 : End ℂ (Fin (0+1) → V)) : End ℂ (Fin (0+1) → V)) (F ((a, b), w)) =
        F ((z • a, (-z) • b), pencilStringResidual 0 w) := by
  have hshift : (shift 0 : End ℂ (Fin (0+1) → V)) = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    have hi : i = Fin.last 0 := by omega
    subst i
    exact BMSZ.Orbit.StringSpace.last x
  intro a b w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hshift,
    LinearMap.zero_apply, smul_zero, add_zero, zero_add]
  funext j
  change z • A (F ((a, b), w) j) =
    F ((z • a, (-z) • b), pencilStringResidual 0 w) j
  rw [he a b w j, ha (a 0) (b 0),
    he (z • a) ((-z) • b) (pencilStringResidual 0 w) j]
  rw [← map_smul f z (a 0, -(b 0))]
  apply congrArg f
  apply Prod.ext
  · rfl
  · change z • (-(b 0)) = (-z) • (b 0)
    rw [smul_neg, neg_smul]

end BMSZ.Theory.LeviExtension.Effective
