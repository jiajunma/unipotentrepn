import CombUnipotent.JInduction.JQuotColumnMap
import CombUnipotent.JInduction.JQuotRealize
import CombUnipotent.JInduction.JQuotRetract
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Before taking a quotient the linear section is the explicit group algebra lift. -/
theorem supported_span_section [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0)  : ∃ s : (U →ₗ[ℂ] Z) →ₗ[ℂ] supportedSpan c, (∀ T, (s T).val = supportedColumn S i.toLinearMap q T) ∧ (∀ T, supportedMap P p f c (s T) = T) := by
  obtain ⟨l0, hl0⟩ := supported_column_linear S i.toLinearMap q
  have hmem : ∀ T, l0 T ∈ supportedSpan c := by
    intro T
    rw [hl0 T]
    exact (supported_column_realizes S P i p f q hp hf c v l ha hS hi u hu hv T).1
  let s : (U →ₗ[ℂ] Z) →ₗ[ℂ] supportedSpan c :=
    l0.codRestrict (supportedSpan c) hmem
  refine ⟨s, ?_, ?_⟩
  · intro T
    change l0 T = supportedColumn S i.toLinearMap q T
    exact hl0 T
  · intro T
    change supportedRestriction P p f (l0 T) = T
    rw [hl0 T]
    exact supported_column_retract S P i p f q hp hf c v l ha hS hi u hu hv T

end BMSZ.Counting.JInduction
