import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.JInduction.JColumnExpand

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- Convolution of a coefficient gives the coefficient of the operated vector. -/
theorem column_forward_sum [Fintype G] (a : G → ℂ) (P : Representation ℂ G X) (f : Dual ℂ X) (x : X) (t : G) :
    (∑ g, a g * f (P (t*g) x)) = f (P t (P.asAlgebraHom (∑ g, a g • MonoidAlgebra.single g (1 : ℂ)) x)) := by
  have hP (g : G) : P (t * g) x = P t (P g x) := by
    rw [map_mul, Module.End.mul_apply]
  rw [column_action_expansion]
  simp only [hP, map_sum, map_smul, smul_eq_mul]

end BMSZ.Counting.JInduction
