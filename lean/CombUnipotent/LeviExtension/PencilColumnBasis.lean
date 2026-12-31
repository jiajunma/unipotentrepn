import CombUnipotent.LeviExtension.PencilColumnPair
import CombUnipotent.LeviExtension.PencilColumnAction
import CombUnipotent.LeviExtension.PencilColumnGrading
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Construct the basis by twisting the second column with D -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W X : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (g : U ≃ₗ[ℂ] V) (D : End ℂ V) (f : ((V × V) × W) ≃ₗ[ℂ] X)

/-- Construct the basis by twisting the second column with D. -/
theorem pencil_column_basis (D : End ℂ V) (f : ((V × V) × W) ≃ₗ[ℂ] X)
    (hg : Nonempty (U ≃ₗ[ℂ] V)) (T : End ℂ X) (N : End ℂ W) (z : ℂ)
    (hx : ∀ a b w, T (f ((a,b),w)) = f ((z • a,(-z) • b),N w))
    (S : End ℂ X) (R : End ℂ W) (hd : ∀ a, D (D a) = a)
    (hs : ∀ a b w, S (f ((a,b),w)) = f ((D b,D a),R w)) :
    ∃ F : ((U × U) × W) ≃ₗ[ℂ] X, (∀ a b w, T (F ((a,b),w)) = F ((z • a,(-z) • b),N w)) ∧ ∀ a b w, S (F ((a,b),w)) = F ((b,a),R w) := by
  obtain ⟨e⟩ := hg
  obtain ⟨F, he⟩ := pencil_column_pair e D f hd
  refine ⟨F, ?_, ?_⟩
  · exact pencil_column_action e D f F he T N z hx
  · exact pencil_column_grading e D f F he S R hd hs

end BMSZ.Theory.LeviExtension.Effective
