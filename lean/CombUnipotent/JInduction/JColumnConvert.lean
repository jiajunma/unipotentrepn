import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- Conjugating the coordinates leaves each simple basis vector unchanged. -/
theorem column_conjugate_sum [Fintype ι] (b s : Basis ι ℂ X) (h : ∀ i j, conj (s.coord j (b i)) = s.coord j (b i)) (u : ι) : (∑ i, conj (b.repr (s u) i) • b i) = s u := by
  classical
  apply (s.ext_elem_iff).mpr
  intro j
  change s.coord j _ = s.coord j (s u)
  have hfix : conj (s.coord j (s u)) = s.coord j (s u) := by
    change conj (s.repr (s u) j) = s.repr (s u) j
    rw [s.repr_self_apply]
    split <;> simp
  have e := congrArg conj (congrArg (s.coord j) (b.sum_repr (s u)))
  simp only [map_sum, map_smul, smul_eq_mul, map_mul, h, hfix] at e
  simpa only [map_sum, map_smul, smul_eq_mul] using e

end BMSZ.Counting.JInduction
