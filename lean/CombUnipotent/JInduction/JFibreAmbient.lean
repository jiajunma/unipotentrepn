import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreFixed
import CombUnipotent.JInduction.JQuotActual
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- Left central projection does not change the ambient operator on supported elements. -/
theorem supported_central_action [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (w : supportedSpan c) : P.asAlgebraHom (centralColumn S * w.val) = P.asAlgebraHom w.val := by
  rw [map_mul]
  apply LinearMap.ext
  intro x
  change P.asAlgebraHom (centralColumn S) (P.asAlgebraHom w.val x) =
    P.asAlgebraHom w.val x
  rw [supported_map_factor S P i p f q hp hf c v l ha w x]
  exact supported_central_on_copy S P i hS _

end BMSZ.Counting.JInduction
