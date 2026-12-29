import CombUnipotent.Theory.JAMSEntryWeight

/-! # The Cartan action on entries and the centralizer of opposite brackets -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module

theorem matrix_nonzero_entry {f : Family} {n : ℕ} {x : f.Lie n} (hx : x ≠ 0) :
    ∃ i j, x.val i j ≠ 0 := by
  classical
  by_contra h
  apply hx
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change x.val i j = 0
  exact not_not.mp (fun hij => h ⟨i, j, hij⟩)

theorem entryWeight_zero {f : Family} {n : ℕ} (i : Fin n) :
    entryWeight f i i = 0 := by
  apply LinearMap.ext
  intro H
  exact sub_self _

theorem entryWeight_separates {f : Family} {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    entryWeight f i j ⟨regularDiagonal f n, regular_mem_diagonal f n⟩ ≠ 0 := by
  intro hzero
  change (regularDiagonal f n).val i i - (regularDiagonal f n).val j j = 0 at hzero
  exact h (regular_diagonal_injective f n (sub_eq_zero.mp hzero))

theorem root_dagger_nonzero {f : Family} {n : ℕ} {x : f.Lie n} (hx : x ≠ 0) :
    dagger x ≠ 0 := by
  intro h
  have h' : x.valᴴ = 0 := by
    have h'' := congrArg (fun y : f.Lie n => y.val) h
    simpa [dagger] using h''
  apply hx
  apply Subtype.ext
  have h'' := congrArg (fun A : Mat n => Aᴴ) h'
  simpa using h''

theorem diagonal_left_bracket {f : Family} {n : ℕ} (H : matrixDiagonal f n) (x : f.Lie n) (i j :
    Fin n) :
    (⁅H.val,x⁆ : f.Lie n).val i j = entryWeight f i j H * x.val i j := by
  rw [← lie_skew]
  change -((⁅x, H.val⁆ : f.Lie n).val i j) =
    (H.val.val i i - H.val.val j j) * x.val i j
  rw [diagonal_bracket_entry x H.val H.property i j, ← neg_mul, neg_sub]

theorem opposite_bracket_diagonal {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x
    : f.Lie n} {y : f.Lie n} (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x) (hy : ∀ H :
    matrixDiagonal f n, ⁅H.val,y⁆ = (-α) H • y) :
    ⁅x,y⁆ ∈ matrixDiagonal f n := by
  let D : matrixDiagonal f n := ⟨regularDiagonal f n, regular_mem_diagonal f n⟩
  have h : ⁅D.val, ⁅x, y⁆⁆ = 0 := by
    rw [leibniz_lie, he D, hy D, smul_lie, lie_smul, LinearMap.neg_apply,
      neg_smul, add_neg_cancel]
  apply (regular_centralizer ⁅x, y⁆).mp
  change ⁅⁅x, y⁆, D.val⁆ = 0
  rw [← lie_skew, h, neg_zero]

end BMSZ.Theory.Paper.JAMS.Family
