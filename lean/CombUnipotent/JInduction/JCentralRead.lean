import CombUnipotent.JInduction.JQuotActual
import CombUnipotent.JInduction.JPowerMap
import CombUnipotent.JInduction.JCentralModel
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- The actual group algebra action has the column power test on all pure inputs. -/
theorem supported_central_read (d : ℕ) (S : Representation ℂ G Z) (P : Representation ℂ G (Powers.space (E := E) ⊤ d)) (i : S.IntertwiningMap P) (p : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] Z) (f : U →ₗ[ℂ] (Powers.space (E := E) ⊤ d)) (q : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (w : supportedSpan c) :
    powerRead d (P.asAlgebraHom w.val) = powerColumn d i.toLinearMap q (supportedMap P p f c w) := by
  refine power_column_operator d i.toLinearMap q (supportedMap P p f c w) (P.asAlgebraHom w.val) ?_
  intro x
  exact supported_map_factor S P i p f q hp hf c v l ha w x

end BMSZ.Counting.JInduction
