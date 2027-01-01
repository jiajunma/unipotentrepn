import CombUnipotent.JInduction.JCentralSection
import CombUnipotent.JInduction.JQuotQuotLift
import CombUnipotent.JInduction.JQuotColumnMap
import CombUnipotent.JInduction.JQuotRetract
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

/-- The algebra-valued central projection descends through the strict quotient. -/
theorem supported_central_descends [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, ∀ x : V, P.asAlgebraHom w.val x = 0) : ∃ (d : (supportedSpan c ⧸ D) →ₗ[ℂ] (U →ₗ[ℂ] Z)) (e : (supportedSpan c ⧸ D) →ₗ[ℂ] MonoidAlgebra ℂ G), (∀ w, d (D.mkQ w) = supportedMap P p f c w) ∧ (∀ w, e (D.mkQ w) = centralColumn S * w.val) ∧ (∀ x, e x = supportedColumn S i.toLinearMap q (d x)) ∧ (∀ x y, e x = e y ↔ d x = d y) := by
  obtain ⟨d, b, hd, hb, hab⟩ :=
    supported_quotient_explicit S P i p f q hp hf c v l ha hS hi u hu hv D hD
  obtain ⟨l0, hl⟩ := supported_column_linear S i.toLinearMap q
  refine ⟨d, l0.comp d, ?_, ?_, ?_, ?_⟩
  · intro w
    exact hd w
  · intro w
    change l0 (d (D.mkQ w)) = centralColumn S * w.val
    rw [hd w, hl (supportedMap P p f c w)]
    exact (supported_central_section S P i p f q hp hf c v l ha hi w).symm
  · intro x
    change l0 (d x) = supportedColumn S i.toLinearMap q (d x)
    exact hl (d x)
  · intro x y
    constructor
    · intro hxy
      change l0 (d x) = l0 (d y) at hxy
      rw [hl (d x), hl (d y)] at hxy
      have h := congrArg (supportedRestriction P p f) hxy
      rw [supported_column_retract S P i p f q hp hf c v l ha hS hi u hu hv (d x),
          supported_column_retract S P i p f q hp hf c v l ha hS hi u hu hv (d y)] at h
      exact h
    · intro hxy
      change l0 (d x) = l0 (d y)
      exact congrArg l0 hxy

end BMSZ.Counting.JInduction
