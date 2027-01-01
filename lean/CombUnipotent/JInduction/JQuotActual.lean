import CombUnipotent.JInduction.JQuotCriterion
import CombUnipotent.JInduction.JQuotPrincipal
import CombUnipotent.JInduction.JQuotAdd
import CombUnipotent.JInduction.JQuotZero
import CombUnipotent.JInduction.JQuotScale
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

/-- The restriction on the domain submodule realizes the complete ambient action. -/
theorem supported_map_factor (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (w : supportedSpan c) (x : V) : P.asAlgebraHom w.val x = i (supportedMap P p f c w (q x)) := by
  have h : ∀ w : supportedSpan c, P.asAlgebraHom w.val x =
      i (supportedRestriction P p f w.val (q x)) :=
    (supported_subspace_test c
      (fun r => P.asAlgebraHom r x = i (supportedRestriction P p f r (q x)))
      (supported_factor_zero P i.toLinearMap p f q x)
      (fun r s hr hs =>
        supported_factor_add P i.toLinearMap p f q x r s hr hs)
      (fun a r hr =>
        supported_factor_smul P i.toLinearMap p f q x r hr a)).mpr (by
          intro j r hr
          exact supported_principal_factor S P i p f q hp hf c v l ha j r hr x)
  rw [supported_map_apply]
  exact h w

end BMSZ.Counting.JInduction
