import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Order.Atoms
import Mathlib.Data.Complex.Basic

/-! # Proper ideals and full central characters -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace
open TwoSidedIdeal

theorem commutator_in_ideal {U : Type} [Ring U] (I : TwoSidedIdeal U) (a v : U) (h : v ∈ I) :
    a * v - v * a ∈ I := by exact I.sub_mem (I.mul_mem_left a v h) (I.mul_mem_right v a h)

theorem central_left_commutator {U : Type} [Ring U] [Algebra ℂ U] (z : Subalgebra.center ℂ U)
    (a v : U) :
    z.val * (a * v - v * a) = a * (z.val * v) - (z.val * v) * a := by
  have h : a * z.val = z.val * a := Subalgebra.mem_center_iff.mp z.property a
  rw [mul_sub, ← mul_assoc z.val a v, ← h, mul_assoc a z.val v, ← mul_assoc z.val v a]

end BMSZ.Theory.Paper.JAMS.AdjointSpace
