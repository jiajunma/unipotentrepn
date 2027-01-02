import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]

/-- A surjective equivariant map from the dual gives an equivalence with the specified underlying map. -/
theorem symmetric_dual_upgrade [FiniteDimensional ℂ X] (A : Representation ℂ G X) (L : Dual ℂ X →ₗ[ℂ] X) (hs : Function.Surjective L) (he : ∀ g f, L (A.dual g f) = A g (L f)) : ∃ e : Representation.Equiv A.dual A, ∀ f, e f = L f := by
  have hdim : finrank ℂ (Dual ℂ X) = finrank ℂ X := Subspace.dual_finrank_eq
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hdim).mpr hs
  let l : Dual ℂ X ≃ₗ[ℂ] X := LinearEquiv.ofBijective L ⟨hi, hs⟩
  have hl : ∀ g, l.toLinearMap.comp (A.dual g) = (A g).comp l.toLinearMap := by
    intro g
    apply LinearMap.ext
    intro f
    exact he g f
  refine ⟨Representation.Equiv.mk (ρ := A.dual) (σ := A) l hl, ?_⟩
  intro f
  rfl

end BMSZ.Counting.JInduction
