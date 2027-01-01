import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreEqual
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

/-- The central and ambient kernels agree on arbitrary supported rows. -/
theorem supported_central_zero_iff [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (w : supportedSpan c) : centralColumn S * w.val = 0 ↔ P.asAlgebraHom w.val = 0 := by
  have h := supported_central_fibres S P i p f q hp hf c v l ha hS hi w
    (0 : supportedSpan c)
  simpa using h

end BMSZ.Counting.JInduction
