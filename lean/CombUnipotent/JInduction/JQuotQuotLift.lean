import CombUnipotent.JInduction.JQuotDescend
import CombUnipotent.JInduction.JQuotStrict
import CombUnipotent.JInduction.JQuotSection
import CombUnipotent.JInduction.JQuotProject
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The descended section retains the normalized matrix representatives. -/
theorem supported_quotient_explicit [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (D : Submodule ℂ (supportedSpan c)) (hD : ∀ w ∈ D, ∀ x : V, P.asAlgebraHom w.val x = 0) : ∃ (a : (supportedSpan c ⧸ D) →ₗ[ℂ] (U →ₗ[ℂ] Z)) (b : (U →ₗ[ℂ] Z) →ₗ[ℂ] (supportedSpan c ⧸ D)), (∀ w, a (D.mkQ w) = supportedMap P p f c w) ∧ (∀ T, ∃ w : supportedSpan c, w.val = supportedColumn S i.toLinearMap q T ∧ b T = D.mkQ w) ∧ (∀ T, a (b T) = T) := by
  obtain ⟨a, ha'⟩ := supported_linear_descent (supportedMap P p f c) D
    (supported_strict_inclusion S P i p f q hp hf c v l ha D hD)
  obtain ⟨s, hs1, hs2⟩ := supported_span_section S P i p f q hp hf c v l ha hS hi u hu hv
  obtain ⟨b, hb1, hb2⟩ := supported_linear_section (supportedMap P p f c) s hs2 D a ha'
  refine ⟨a, b, ha', ?_, hb2⟩
  intro T
  exact ⟨s T, hs1 T, hb1 T⟩

end BMSZ.Counting.JInduction
