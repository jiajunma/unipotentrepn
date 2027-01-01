import CombUnipotent.JInduction.JQuotKernel
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- An annihilating strict space is contained in the supported kernel. -/
theorem supported_strict_inclusion
    (S : Representation ℂ G Z) (P : Representation ℂ G V)
    (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V)
    (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z)
    (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G)
    (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ)
    (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j))
    (D : Submodule ℂ (supportedSpan c))
    (hD : ∀ w ∈ D, ∀ x : V, P.asAlgebraHom w.val x = 0) :
    D ≤ LinearMap.ker (supportedMap P p f c) := by
  intro w hw
  exact (supported_map_kernel S P i p f q hp hf c v l ha w).mpr (hD w hw)

end BMSZ.Counting.JInduction
