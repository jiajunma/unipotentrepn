import CombUnipotent.AC.ReesPlaneTypes

/-! # Regular parameter actions in a polynomial ambient family
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical
open BMSZ.Analysis.SectionTen.HarishChandra

variable {G A M E : Type} [Group G] [Ring A] [Algebra ℂ A] [AddCommGroup M]
    [Module A M] [AddCommGroup E] [Module ℂ E]
    (τ : Plane →ₐ[ℂ] A) (v : G →* Aˣ) (u : G →* End ℂ E)
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] Plane ⊗[ℂ] E)
    (hj : Function.Injective j)
    (hP : ∀ r : Plane, ∀ x : M, j (τ r • x : M) = r • j x)
    (he : ∀ g x, j (operators v (ModuleCat.of A M) g x) = (u g).lTensor Plane (j x))

variable (hc : ∀ r : Plane, ∀ z, Commute (τ r) z)

/-- The actual parameter operators, without choosing endomorphism lifts. -/
def planeAction (M : Type) [AddCommGroup M] [Module A M] (i : Fin 2) : End A M where
  toFun x := τ (MvPolynomial.X i) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' z x := by
    change τ (MvPolynomial.X i) • (z • x) = z • τ (MvPolynomial.X i) • x
    rw [← mul_smul,← mul_smul,(hc _ z).eq]

theorem plane_commute (M : Type) [AddCommGroup M] [Module A M] (i l : Fin 2) :
    Commute (planeAction τ hc M i) (planeAction τ hc M l) := by
  apply LinearMap.ext
  intro x
  change τ (MvPolynomial.X i) • (τ (MvPolynomial.X l) • x) =
    τ (MvPolynomial.X l) • (τ (MvPolynomial.X i) • x)
  rw [← mul_smul,← mul_smul,(hc _ _).eq]

include hj hP in
theorem plane_regular (i : Fin 2) : Function.Injective (planeAction τ hc M i) := by
  intro x y e
  apply hj
  apply smul_right_injective (Plane ⊗[ℂ] E) (MvPolynomial.X_ne_zero (R := ℂ) i)
  exact (hP (MvPolynomial.X i) x).symm.trans ((congrArg j e).trans (hP _ y))

end BMSZ.AC.Rees
