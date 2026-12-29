import CombUnipotent.AC.ReesFamilyGrading
import CombUnipotent.AC.ReesActionPart

/-! # The generated action retains the given family degree maps
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G A L : Type} [Group G] [Ring A] [Algebra ℂ A] [AddCommGroup L] [Module ℂ L]
    (τ : Plane →ₐ[ℂ] A) (D : L →ₗ[ℂ] A) (v : G →* Aˣ)
variable {S : Subalgebra ℂ A}
    (σ : Plane →ₐ[ℂ] S) (F : L →ₗ[ℂ] S)
    (hσ : ∀ r, S.val (σ r) = τ r) (hF : ∀ x, S.val (F x) = D x)

include hσ hF in
theorem inside_grading (M : Type) [AddCommGroup M] [Module A M]
    (hd : familyGrading (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D M) :
    familyGrading (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) F M := by
  letI := Module.compHom M (algebraMap ℂ A)
  obtain ⟨E,he,hp,hq,hr⟩ := hd
  refine ⟨E,he,?_,?_,?_⟩
  · change raises E (fun x : M ↦ S.val (σ (MvPolynomial.X 0)) • x)
    rw [hσ]
    exact hp
  · change raises E (fun x : M ↦ S.val (σ (MvPolynomial.X 1)) • x)
    rw [hσ]
    exact hq
  · intro l
    change raises E (fun x : M ↦ S.val (F l) • x)
    rw [hF]
    exact hr l

end BMSZ.AC.Rees
