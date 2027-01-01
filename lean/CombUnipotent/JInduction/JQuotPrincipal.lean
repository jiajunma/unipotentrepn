import CombUnipotent.JInduction.JQuotBasis
import CombUnipotent.JInduction.JQuotAdd
import CombUnipotent.JInduction.JQuotZero
import CombUnipotent.JInduction.JQuotScale
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Ambient factorization holds on each original left span. -/
theorem supported_principal_factor (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (j : ι) (r : MonoidAlgebra ℂ G) (hr : r ∈ leftColumnSpan (c j)) (x : V) : P.asAlgebraHom r x = i (supportedRestriction P p f r (q x)) := by
  unfold leftColumnSpan at hr
  induction hr using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact supported_translate_factor S P i p f q hp hf c v l ha g j x
  | zero =>
      exact supported_factor_zero P i.toLinearMap p f q x
  | add a b _ _ iha ihb =>
      exact supported_factor_add P i.toLinearMap p f q x a b iha ihb
  | smul a s _ ihs =>
      exact supported_factor_smul P i.toLinearMap p f q x s ihs a

end BMSZ.Counting.JInduction
