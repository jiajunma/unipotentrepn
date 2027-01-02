import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.JInduction.JColumnConvert

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- Reality of the entries passes to the inverse change of basis. -/
theorem column_real_coefficients [Fintype ι] (b s : Basis ι ℂ X) (h : ∀ i j, conj (s.coord j (b i)) = s.coord j (b i)) (u : ι) (j : ι) : conj (b.repr (s u) j) = b.repr (s u) j := by
  classical
  have h' := congrArg (b.coord j) (column_conjugate_sum b s h u)
  simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply,
    Basis.repr_self_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] using h'

end BMSZ.Counting.JInduction
