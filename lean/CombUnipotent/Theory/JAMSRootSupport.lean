import CombUnipotent.Theory.JAMSRootEntries

/-! # Recognition of root vectors by their nonzero matrix entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module

theorem weight_of_entry {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x : f.Lie n}
    (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x) {i j : Fin n} (hn : x.val i j ≠ 0) :
    α = entryWeight f i j := by
  apply LinearMap.ext
  intro H
  apply mul_right_cancel₀ hn
  have h := congrArg (fun y : f.Lie n ↦ y.val i j) (he H)
  rw [diagonal_left_bracket] at h
  exact h.symm

theorem root_of_support {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x : f.Lie n}
    (h : ∀ i j, x.val i j ≠ 0 → α = entryWeight f i j) :
    ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x := by
  intro H
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rw [diagonal_left_bracket]
  change entryWeight f i j H * x.val i j = α H * x.val i j
  by_cases hx : x.val i j = 0
  · simp [hx]
  · rw [h i j hx]

theorem entryWeight_ne_zero {f : Family} {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    entryWeight f i j ≠ 0 := by
  intro heq
  apply entryWeight_separates (f := f) (n := n) h
  rw [heq]
  simp

theorem entryWeight_swap {f : Family} {n : ℕ} (i j : Fin n) :
    entryWeight f j i = -entryWeight f i j := by
  apply LinearMap.ext
  intro H
  change H.val.val j j - H.val.val i i = -(H.val.val i i - H.val.val j j)
  exact (neg_sub _ _).symm

end BMSZ.Theory.Paper.JAMS.Family
