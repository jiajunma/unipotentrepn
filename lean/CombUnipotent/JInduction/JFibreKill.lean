import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreNull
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

/-- The strict space acting trivially is killed by the central endomorphism. -/
theorem supported_central_annihilator [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (M : supportedSpan c →ₗ[ℂ] supportedSpan c) (hm : ∀ w, (M w).val = centralColumn S * w.val) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, P.asAlgebraHom w.val = 0) : D ≤ LinearMap.ker M := by
  intro w hw
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  rw [hm]
  exact (supported_central_zero_iff S P i p f q hp hf c v l ha hS hi w).mpr (hD w hw)

end BMSZ.Counting.JInduction
