import CombUnipotent.JInduction.JCentralLeft
import CombUnipotent.JInduction.JCentralRestrict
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

/-- The central projection in the actual algebra equals the explicit section after restriction. -/
theorem supported_central_section [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hi : Function.Injective i) (w : supportedSpan c) : centralColumn S * w.val = supportedColumn S i.toLinearMap q (supportedMap P p f c w) := by
  rw [central_column_mul, supported_central_restrict S P i p f q hp hf c v l ha hi w]
  rfl

end BMSZ.Counting.JInduction
