import CombUnipotent.JInduction.JCentralRead
import CombUnipotent.JInduction.JCentralEquality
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

/-- The complete power tests on the original supported span detect equality on the central summand. -/
theorem supported_power_test_iff (d : ℕ) [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G (Powers.space (E := E) ⊤ d)) (i : S.IntertwiningMap P) (p : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] Z) (f : U →ₗ[ℂ] (Powers.space (E := E) ⊤ d)) (q : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (w : supportedSpan c) (y : supportedSpan c) : powerRead d (P.asAlgebraHom w.val) = powerRead d (P.asAlgebraHom y.val) ↔ centralColumn S * w.val = centralColumn S * y.val := by
  rw [supported_central_read d S P i p f q hp hf c v l ha w,
      supported_central_read d S P i p f q hp hf c v l ha y,
      (power_column_injective d i.toLinearMap q f hi hf).eq_iff]
  exact (supported_central_equal S P i p f q hp hf c v l ha hS hi u hu hv w y).symm

end BMSZ.Counting.JInduction
