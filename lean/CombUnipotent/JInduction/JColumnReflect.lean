import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.JInduction.JColumnAtOne
import CombUnipotent.JInduction.JColumnCompute
import CombUnipotent.JInduction.JColumnReverse

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- A real group algebra element acting nontrivially also acts nontrivially on the dual. -/
theorem column_dual_support [Fintype G] (a : G → ℂ) (ha : ∀ g, conj (a g) = a g) (P : Representation ℂ G X) (hn : P.asAlgebraHom (∑ g, a g • MonoidAlgebra.single g (1 : ℂ)) ≠ 0) : P.dual.asAlgebraHom (∑ g, a g • MonoidAlgebra.single g (1 : ℂ)) ≠ 0 := by
  intro hz
  apply hn
  apply LinearMap.ext
  intro x
  change P.asAlgebraHom _ x = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  simpa only [map_one, Module.End.one_apply] using
    column_adjoint_at_one a ha
      (fun t => f (P t x))
      (fun t => f (P t (P.asAlgebraHom (∑ g, a g • MonoidAlgebra.single g (1 : ℂ)) x)))
      (column_forward_sum a P f x)
      (column_inverse_sum a P hz f _)

end BMSZ.Counting.JInduction
