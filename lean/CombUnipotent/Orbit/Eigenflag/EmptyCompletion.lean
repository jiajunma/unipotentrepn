import CombUnipotent.Orbit.Eigenflag.EmptyRing
import CombUnipotent.Orbit.Eigenflag.CompletePolynomialModel
import CombUnipotent.Orbit.Eigenflag.NormalizedFibre
import Mathlib.RingTheory.MvPowerSeries.Order

/-! # Completion in the original scalar and the unique empty plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

open MvPolynomial

variable {τ : Type} {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {s : MvPolynomial τ ℂ}

open AdicCompletion
variable [Finite τ]

/-- With an empty added plane the completed image is an entire
power series ring in the original parameter. -/
theorem empty_completion
    (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) (hs : ∀ a, aeval (b a) s = a.2) :
    ∃ e : image_completion T xs 0 b ≃ₐ[ℂ] MvPowerSeries Unit ℂ,
      e (image_class T xs 0 b s) = MvPowerSeries.X () ∧
      (e (image_class T xs 0 b s)).order = 1 := by
  obtain ⟨g,hg,hi⟩ := empty_ring hp h₂ ht hc hs
  obtain ⟨e,he⟩ := complete_polynomial_model g hi
  have h : e (image_class T xs 0 b s) = MvPowerSeries.X () := by
    change e (of _ _ (Ideal.Quotient.mk (image_equations T xs 0 b) s)) = _
    rw [he,hg]
    exact aeval_X _ _
  refine ⟨e,h,?_⟩
  rw [h,MvPowerSeries.X,MvPowerSeries.order_monomial_of_ne_zero one_ne_zero,
    Finsupp.degree_single,Nat.cast_one]

theorem empty_planes (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) :
    Nonempty (central_planes C T xs 0) ∧ Subsingleton (central_planes C T xs 0) := by
  have he (Q : Submodule ℂ V) : admissible C T xs 0 Q ↔ Q = ⊥ :=
    (incidence_zero ht).symm.trans ((empty_image hp h₂ ht hc).2.1 0 Q)
  exact ⟨⟨⟨⊥,(he _).mpr rfl⟩⟩,⟨fun x y ↦ Subtype.ext
    (((he _).mp x.prop).trans ((he _).mp y.prop).symm)⟩⟩

end BMSZ.Orbit.Eigenflag
