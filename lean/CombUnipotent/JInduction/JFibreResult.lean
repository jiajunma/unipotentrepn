import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreEnd
import CombUnipotent.JInduction.JFibreRepeat
import CombUnipotent.JInduction.JFibreKill
import CombUnipotent.JInduction.JFibreDescend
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

/-- Central multiplication gives the actual quotient projection with its exact residual kernel. -/
theorem supported_central_projection [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, P.asAlgebraHom w.val = 0)  : ∃ M : supportedSpan c →ₗ[ℂ] supportedSpan c, (∀ w, (M w).val = centralColumn S * w.val) ∧ ∃ Q : (supportedSpan c ⧸ D) →ₗ[ℂ] (supportedSpan c ⧸ D), (∀ a, Q (D.mkQ a) = D.mkQ (M a)) ∧ (∀ x, Q (Q x) = Q x) ∧ (∀ a b, D.mkQ (M a) = D.mkQ (M b) ↔ M a = M b) ∧ (LinearMap.ker Q : Set (supportedSpan c ⧸ D)) = Set.range (fun a => D.mkQ (a - M a)) := by
  obtain ⟨M, hm⟩ := supported_left_endomorphism c (centralColumn S)
  refine ⟨M, hm, ?_⟩
  have hM : ∀ w, M (M w) = M w := fun w =>
    supported_central_twice S hS c M hm w
  have hD' : D ≤ LinearMap.ker M :=
    supported_central_annihilator S P i p f q hp hf c v l ha hS hi M hm D hD
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ :=
    supported_projection_descends D M hM hD'
  exact ⟨Q, hQ1, hQ2, hQ3, hQ4⟩

end BMSZ.Counting.JInduction
