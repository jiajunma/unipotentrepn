import CombUnipotent.JInduction.JQuotQuotLift
import CombUnipotent.JInduction.JQuotOnto
import CombUnipotent.JInduction.JQuotQuotKernel
import CombUnipotent.JInduction.JQuotRemainder
import CombUnipotent.JInduction.JQuotUniqueness
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Restriction on the actual strict quotient has a specified section and an exact residual kernel. -/
theorem supported_quotient_section [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, ∀ x : V, P.asAlgebraHom w.val x = 0) : ∃ (a : (supportedSpan c ⧸ D) →ₗ[ℂ] (U →ₗ[ℂ] Z)) (b : (U →ₗ[ℂ] Z) →ₗ[ℂ] (supportedSpan c ⧸ D)), (∀ w, a (D.mkQ w) = supportedMap P p f c w) ∧ (∀ T, ∃ w : supportedSpan c, w.val = supportedColumn S i.toLinearMap q T ∧ b T = D.mkQ w) ∧ (∀ T, a (b T) = T) ∧ Function.Surjective a ∧ Function.Injective b ∧ (∀ w, D.mkQ w ∈ LinearMap.ker a ↔ ∀ x : V, P.asAlgebraHom w.val x = 0) ∧ ∀ x, ∃! yz : (U →ₗ[ℂ] Z) × (supportedSpan c ⧸ D), yz.2 ∈ LinearMap.ker a ∧ x = b yz.1 + yz.2 := by
  obtain ⟨a, b, hmk, hcol, hright⟩ :=
    supported_quotient_explicit S P i p f q hp hf c v l ha hS hi u hu hv D hD
  refine ⟨a, b, hmk, hcol, hright, ?_, ?_, ?_, ?_⟩
  · exact (supported_linear_surjective a b hright).1
  · exact (supported_linear_surjective a b hright).2
  · intro w
    exact supported_quotient_kernel S P i p f q hp hf c v l ha D a hmk w
  · intro x
    refine ⟨(a x, x - b (a x)), ?_, ?_⟩
    · refine ⟨supported_linear_residual a b hright x, ?_⟩
      change x = b (a x) + (x - b (a x))
      rw [add_comm, sub_add_cancel]
    · intro yz hyz
      obtain ⟨h₁, h₂⟩ :=
        supported_linear_unique a b hright x yz.2 yz.1 hyz.1 hyz.2
      apply Prod.ext
      · exact h₁
      · exact h₂

end BMSZ.Counting.JInduction
