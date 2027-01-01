import CombUnipotent.JInduction.JCentralSection
import CombUnipotent.JInduction.JQuotRealize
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

/-- Under row reconstruction the projected value belongs to the original sum of left spans. -/
theorem supported_central_mem [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P)
    (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U)
    (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y)
    (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ)
    (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j))
    (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U)
    (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0)
    (w : supportedSpan c) :
    centralColumn S * w.val ∈ supportedSpan c := by
  rw [supported_central_section S P i p f q hp hf c v l ha hi w]
  exact (supported_column_realizes S P i p f q hp hf c v l ha hS hi u hu hv _).1

end BMSZ.Counting.JInduction
