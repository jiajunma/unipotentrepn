import CombUnipotent.AC.ReesActionPart
import CombUnipotent.AC.ReesRestrictFinite
import CombUnipotent.AC.ReesRestrictGeneration
import CombUnipotent.AC.ReesRestrictImage
import CombUnipotent.AC.ReesOrderEvaluation

/-! # The smaller action has the same Lie operators and the same finite generators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G A L : Type} [Group G] [Ring A] [Algebra ℂ A] [AddCommGroup L] [Module ℂ L]
    (τ : Plane →ₐ[ℂ] A) (D : L →ₗ[ℂ] A) (v : G →* Aˣ)
variable {S : Subalgebra ℂ A}
    (σ : Plane →ₐ[ℂ] S) (F : L →ₗ[ℂ] S) (w : G →* Sˣ)
    (hσ : ∀ r, S.val (σ r) = τ r) (hF : ∀ x, S.val (F x) = D x)
    (hw : ∀ g, S.val (w g : S) = (v g : A))

include hσ hF hw in
theorem inside_generation (hs : actionPart τ D v = S) :
    actionPart σ F w = ⊤ := by
  apply restricted_generation
  rw [Set.image_union,restricted_image,← Set.range_comp]
  simp only [Function.comp_def,hσ,hF,hw]
  exact hs

include hσ hF in
theorem inside_finite (M : Type) [AddCommGroup M] [Module A M]
    [Module.Finite (lieAlgebraPart (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D) M] :
    Module.Finite (lieAlgebraPart (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) F) M := by
  apply restricted_finite S _ (lieAlgebraPart (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D)
  rw [lieAlgebraPart,AlgHom.map_adjoin,restricted_image]
  simp only [hσ,hF]

end BMSZ.AC.Rees
