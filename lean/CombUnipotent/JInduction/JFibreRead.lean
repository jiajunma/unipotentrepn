import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreEqual
import CombUnipotent.JInduction.JPowerInjective
import CombUnipotent.JInduction.JCentralModel
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The homogeneous test detects the central value for any list of rows. -/
theorem supported_incomplete_power (d : ℕ) [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G (Powers.space (E := E) ⊤ d)) (i : S.IntertwiningMap P) (p : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] Z) (f : U →ₗ[ℂ] (Powers.space (E := E) ⊤ d)) (q : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (w : supportedSpan c) (y : supportedSpan c) : powerRead d (P.asAlgebraHom w.val) = powerRead d (P.asAlgebraHom y.val) ↔ centralColumn S * w.val = centralColumn S * y.val := by
  rw [supported_central_fibres S P i p f q hp hf c v l ha hS hi w y]
  exact (power_read_injective d E).eq_iff

end BMSZ.Counting.JInduction
