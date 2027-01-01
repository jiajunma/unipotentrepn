import CombUnipotent.JInduction.JSupportAllGive
import CombUnipotent.JInduction.JSupportEnough
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Retaining one representative of each label still supports all lifts. -/
theorem matrix_lift_label_selection [Fintype I] [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (hv : ∀ j, v j ≠ 0) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (hl : Function.Surjective l) : ∃ s : I → ι, (∀ d, l (s d) = d) ∧ ∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp b) ∈ (⨆ d : I, leftColumnSpan (c (s d))) := by
  classical
  choose s hs using hl
  refine ⟨s, hs, matrix_lift_all_sufficient S hS (fun d : I => c (s d)) b ?_⟩
  apply column_all_labels_suffice S (fun d : I => c (s d)) b e
    (fun d : I => l (s d)) (fun d : I => v (s d))
  · intro d
    exact hv (s d)
  · intro d z
    exact ha (s d) z
  · intro d
    exact ⟨d, hs d⟩

end BMSZ.Counting.JInduction
