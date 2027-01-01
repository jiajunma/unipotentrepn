import CombUnipotent.JInduction.JQuotChoice
import CombUnipotent.JInduction.JQuotRealize
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The chosen projection recovers every input operator. -/
theorem supported_column_retract [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (T : U →ₗ[ℂ] Z) :
    supportedRestriction P p f (supportedColumn S i.toLinearMap q T) = T := by
  exact supported_choice P i.toLinearMap p f q hp hf (supportedColumn S i.toLinearMap q T) T (supported_column_realizes S P i p f q hp hf c v l ha hS hi u hu hv T).2

end BMSZ.Counting.JInduction
