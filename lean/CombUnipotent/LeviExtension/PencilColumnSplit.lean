import CombUnipotent.LeviExtension.PencilColumnNormalized
import CombUnipotent.LeviExtension.PencilColumnInverse
import CombUnipotent.LeviExtension.PencilColumnDiagonal
import CombUnipotent.LeviExtension.PencilColumnSwap
import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Normalize a pencil column and apply its inverse coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V)
    (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Normalize a pencil column and apply its inverse coordinates. -/
theorem pencil_column_split (he : Q.ε = 1) (hd : Q.d = 1)
    (hg : Q.gradingSignature = (1, 1)) :
    ∃ (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V),
      A ∈ Q.p ∧ (∀ a b : ℂ, A (f (a, b)) = f (a, -b)) ∧
        ∀ a b : ℂ, Q.S (f (a, b)) = f (b, a) := by
  obtain ⟨A₀, u₀, v₀, hA, ha, hb, hs, huu, hvv, huv⟩ :=
    pencil_column_normalized Q he hd hg
  obtain ⟨f₀, hf⟩ :=
    pencil_column_inverse Q u₀ v₀ he huu hvv huv hg
  refine ⟨A₀, f₀, hA, ?_, ?_⟩
  · exact pencil_column_diagonal u₀ v₀ A₀ f₀ hf ha hb
  · exact pencil_column_swap Q u₀ v₀ A₀ f₀ hf hs

end BMSZ.Theory.LeviExtension.Effective
