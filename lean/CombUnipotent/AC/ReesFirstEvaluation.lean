import CombUnipotent.AC.ReesFirstSpecial
import CombUnipotent.AC.ReesSliceLift
import CombUnipotent.AC.ReesPolynomialIntertwine

/-! # The actual symbol projection is evaluation at the scalar zero
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {A M : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] (p q : End A M) (h : Commute p q)
    (a b : A) (ha : ∀ x, p x = a • x) (hb : ∀ x, q x = b • x)
    (D : Q.g →ₗ[ℂ] A)
variable {R : Type} [Ring R] [Algebra ℂ R] (σ : A →ₐ[ℂ] R)
    (hs : Function.Surjective σ) (hz : killed σ.toRingHom (finalFibre q p h.symm))
    (ι : RingOf Q →ₐ[ℂ] R)
    (hi : ∀ l, ι (coordinate Q l) = σ (D (HC.direction Q l)))

include hb hi in
theorem first_evaluation
    (μ : RingOf Q →ₐ[ℂ] firstAlgebra q p h.symm)
    (ν : Polynomial (RingOf Q) →ₐ[ℂ] firstAlgebra q p h.symm)
    (hμ : ∀ l, μ (coordinate Q l) = firstMap q p h.symm ℂ (D (HC.direction Q l)))
    (hC : ∀ z, ν (Polynomial.C z) = μ z)
    (hX : ν Polynomial.X = firstMap q p h.symm ℂ b) :
    let m := firstSpecial q p h.symm ℂ σ hs hz
    ∀ f l, m (ν f • l) = ι (f.eval 0) • m l := by
  apply polynomial_intertwine
  · intro z l
    obtain ⟨d,hd,hd'⟩ := slice_lift σ (firstMap q p h.symm ℂ) ι μ
      (fun u ↦ ⟨D (HC.direction Q u),hi u,hμ u⟩) z
    rw [hC,hd',hd]
    exact first_special_smul q p h.symm ℂ σ hs hz d l
  intro l
  rw [hX,← scalar_smul q p h.symm ℂ b hb]
  exact first_special_scalar q p h.symm ℂ σ hs hz l

end BMSZ.AC.Rees
