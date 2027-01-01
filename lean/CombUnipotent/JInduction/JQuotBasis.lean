import CombUnipotent.JInduction.JQuotMove
import CombUnipotent.JInduction.JQuotValue
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Every listed translate factors through the same pair of maps. -/
theorem supported_translate_factor (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (g : G) (j : ι) (x : V) :
    P.asAlgebraHom (MonoidAlgebra.single g (1 : ℂ) * c j) x = i (supportedRestriction P p f (MonoidAlgebra.single g (1 : ℂ) * c j) (q x)) := by
  rw [supported_translate_action S P i q c v l ha g j x]
  rw [supported_translate_value S P i p f q hp hf c v l ha g j (q x)]
  exact (i.toLinearMap.map_smul (l j (q x)) (S g (v j))).symm

end BMSZ.Counting.JInduction
