import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreRead
import CombUnipotent.JInduction.JFibreKill
import CombUnipotent.JInduction.JQuotDescend
import CombUnipotent.JInduction.JFibreRepeat
import CombUnipotent.JInduction.JFibreCancel
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JCentralModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The quotient projection has precisely the fibres of the ambient power test. -/
theorem supported_projection_read (d : ℕ) [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G (Powers.space (E := E) ⊤ d)) (i : S.IntertwiningMap P) (p : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] Z) (f : U →ₗ[ℂ] (Powers.space (E := E) ⊤ d)) (q : (Powers.space (E := E) ⊤ d) →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (M : supportedSpan c →ₗ[ℂ] supportedSpan c) (hm : ∀ w, (M w).val = centralColumn S * w.val) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, P.asAlgebraHom w.val = 0) (Q : (supportedSpan c ⧸ D) →ₗ[ℂ] (supportedSpan c ⧸ D)) (hq : ∀ a, Q (D.mkQ a) = D.mkQ (M a)) (w : supportedSpan c) (y : supportedSpan c) : powerRead d (P.asAlgebraHom w.val) = powerRead d (P.asAlgebraHom y.val) ↔ Q (D.mkQ w) = Q (D.mkQ y) := by
  have hk := supported_central_annihilator S P i p f q hp hf c v l ha hS hi M hm D hD
  obtain ⟨L, hl⟩ := supported_linear_descent M D hk
  rw [hq w, hq y]
  rw [supported_projected_classes D M (supported_central_twice S hS c M hm) L hl w y]
  rw [supported_incomplete_power d S P i p f q hp hf c v l ha hS hi w y]
  constructor
  · intro h
    apply Subtype.ext
    rw [hm w, hm y]
    exact h
  · intro h
    have h' := congrArg Subtype.val h
    rw [hm w, hm y] at h'
    exact h'

end BMSZ.Counting.JInduction
