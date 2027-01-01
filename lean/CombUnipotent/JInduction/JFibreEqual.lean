import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreAmbient
import CombUnipotent.JInduction.JCentralSection
import CombUnipotent.JInduction.JQuotApply
import CombUnipotent.JInduction.JQuotActual
import CombUnipotent.JInduction.JQuotSubtype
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

/-- Equality of central values is equality of ambient actions even for incomplete rows. -/
theorem supported_central_fibres [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (w : supportedSpan c) (y : supportedSpan c) : centralColumn S * w.val = centralColumn S * y.val ↔ P.asAlgebraHom w.val = P.asAlgebraHom y.val := by
  constructor
  · intro h
    have h' := congrArg (fun r => P.asAlgebraHom r) h
    have hw := supported_central_action S P i p f q hp hf c v l ha hS w
    have hy := supported_central_action S P i p f q hp hf c v l ha hS y
    exact hw.symm.trans (h'.trans hy)
  · intro h
    have hmap : supportedMap P p f c w = supportedMap P p f c y := by
      apply LinearMap.ext
      intro t
      simp only [supported_map_apply, supported_restriction_apply]
      rw [h]
    rw [supported_central_section S P i p f q hp hf c v l ha hi w,
      supported_central_section S P i p f q hp hf c v l ha hi y]
    exact congrArg (supportedColumn S i.toLinearMap q) hmap

end BMSZ.Counting.JInduction
