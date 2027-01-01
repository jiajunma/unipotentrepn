import CombUnipotent.JInduction.JQuotApply
import CombUnipotent.JInduction.JQuotMove
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Restriction of the translate evaluates its row on the original input. -/
theorem supported_translate_value (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (g : G) (j : ι) (u : U) :
    supportedRestriction P p f (MonoidAlgebra.single g (1 : ℂ) * c j) u = l j u • S g (v j) := by
  rw [supported_restriction_apply]
  rw [supported_translate_action S P i q c v l ha g j (f u)]
  rw [map_smul, hf u, hp]

end BMSZ.Counting.JInduction
