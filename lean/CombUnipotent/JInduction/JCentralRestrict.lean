import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JQuotActual
import CombUnipotent.JInduction.JCentralModel
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- The simple action of each supported element is the restriction composed with the row map on the simple. -/
theorem supported_central_restrict (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hi : Function.Injective i) (w : supportedSpan c) : S.asAlgebraHom w.val = (supportedMap P p f c w).comp (q.comp i.toLinearMap) := by
  apply LinearMap.ext
  intro z
  apply hi
  calc
    i (S.asAlgebraHom w.val z) = P.asAlgebraHom w.val (i z) :=
      (central_column_intertwiner S P i w.val z).symm
    _ = i (supportedMap P p f c w (q (i z))) :=
      supported_map_factor S P i p f q hp hf c v l ha w (i z)
    _ = i (((supportedMap P p f c w).comp (q.comp i.toLinearMap)) z) := rfl

end BMSZ.Counting.JInduction
