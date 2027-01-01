import CombUnipotent.JInduction.JQuotRows
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The explicit matrix column is supported and acts on the entire ambient space. -/
theorem supported_column_realizes [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (hv : ∀ j, v j ≠ 0) (T : U →ₗ[ℂ] Z) : supportedColumn S i.toLinearMap q T ∈ supportedSpan c ∧ (∀ x, P.asAlgebraHom (supportedColumn S i.toLinearMap q T) x = i (T (q x))) := by
  have h := supported_matrix_section S hS P i hi c (fun j => (l j).comp q) v u hv ha T q
    (supported_row_reconstruct q l u hu)
  simp only [supportedColumn, supportedSpan] at h ⊢
  tauto

end BMSZ.Counting.JInduction
