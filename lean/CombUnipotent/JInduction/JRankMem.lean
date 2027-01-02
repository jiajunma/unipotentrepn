import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Vectors in the column space are exactly group algebra translates. -/
theorem rank_column_mem (P : Representation ℂ G V) (v : V) (x : V) :
    x ∈ rankColumn P v ↔ ∃ a : MonoidAlgebra ℂ G, P.asAlgebraHom a v = x := by
  change P.asModuleEquiv.symm x ∈ Submodule.span (MonoidAlgebra ℂ G) {P.asModuleEquiv.symm v} ↔
    ∃ a : MonoidAlgebra ℂ G, P.asAlgebraHom a v = x
  rw [Submodule.mem_span_singleton]
  rfl

end BMSZ.Counting.JInduction
