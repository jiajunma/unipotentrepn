import CombUnipotent.JInduction.JCentralDescent
import CombUnipotent.JInduction.JCentralRead
import CombUnipotent.JInduction.JPowerDetect
import CombUnipotent.JInduction.JCentralModel
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- On the original strict quotient the power tests and central projection have the same fibres. -/
theorem supported_quotient_power_test (d : ℕ) [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G (Powers.space (E := E) ⊤ d)) (i : S.IntertwiningMap P) (p : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] Z) (f : U →ₗ[ℂ] (Powers.space (E := E) ⊤ d)) (q : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, ∀ x : (Powers.space (E := E) ⊤ d), P.asAlgebraHom w.val x = 0) : ∃ (a : (supportedSpan c ⧸ D) →ₗ[ℂ] (U →ₗ[ℂ] Z)) (e : (supportedSpan c ⧸ D) →ₗ[ℂ] MonoidAlgebra ℂ G), (∀ w, a (D.mkQ w) = supportedMap P p f c w) ∧ (∀ w, e (D.mkQ w) = centralColumn S * w.val) ∧ (∀ w, powerColumn d i.toLinearMap q (a (D.mkQ w)) = powerRead d (P.asAlgebraHom w.val)) ∧ ∀ x y, powerColumn d i.toLinearMap q (a x) = powerColumn d i.toLinearMap q (a y) ↔ e x = e y := by
  obtain ⟨a, e, ha', he', _, hfa⟩ :=
    supported_central_descends S P i p f q hp hf c v l ha hS hi u hu hv D hD
  refine ⟨a, e, ha', he', ?_, ?_⟩
  · intro w
    rw [ha' w]
    exact (supported_central_read d S P i p f q hp hf c v l ha w).symm
  · intro x y
    rw [(power_column_injective d i.toLinearMap q f hi hf).eq_iff]
    exact (hfa x y).symm

end BMSZ.Counting.JInduction
