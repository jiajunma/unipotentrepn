import CombUnipotent.JInduction.JQuotActual
import CombUnipotent.JInduction.JQuotApply
import CombUnipotent.JInduction.JQuotSubtype
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The supported kernel consists of elements acting trivially on the entire ambient space. -/
theorem supported_map_kernel (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (w : supportedSpan c) : w ∈ LinearMap.ker (supportedMap P p f c) ↔ ∀ x : V, P.asAlgebraHom w.val x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hw x
    rw [supported_map_factor S P i p f q hp hf c v l ha w x, hw]
    simp
  · intro hw
    apply LinearMap.ext
    intro y
    rw [supported_map_apply, supported_restriction_apply, hw (f y), map_zero]
    simp

end BMSZ.Counting.JInduction
