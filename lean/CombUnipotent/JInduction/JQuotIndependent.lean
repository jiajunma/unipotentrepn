import CombUnipotent.JInduction.JQuotChoice
import CombUnipotent.JInduction.JQuotActual
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Restriction to the supported sum is independent of projection and section. -/
theorem supported_map_independent (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (p' : V →ₗ[ℂ] Z) (f' : U →ₗ[ℂ] V) (hp' : ∀ z, p' (i z) = z) (hf' : ∀ y, q (f' y) = y) : supportedMap P p' f' c = supportedMap P p f c := by
  apply LinearMap.ext
  intro w
  change supportedRestriction P p' f' w.val = supportedMap P p f c w
  apply supported_choice P i.toLinearMap p' f' q hp' hf' w.val (supportedMap P p f c w)
  intro x
  exact supported_map_factor S P i p f q hp hf c v l ha w x

end BMSZ.Counting.JInduction
