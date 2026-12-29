import CombUnipotent.Theory.JAMSMatrixFlag
import CombUnipotent.Theory.JAMSOppositeWeight
import CombUnipotent.Theory.JAMSRootNonvanishing

/-! # Normalized opposite root vectors on the actual matrix flag -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module
open BMSZ.Counting.Continuation.AV

theorem matrix_root_pair {f : Family} {n : ℕ} {α : (matrixFlag f n).Weight} (ha : (matrixFlag f
    n).Positive α) :
    ∃ h : (matrixFlag f n).h, α h = 2 ∧ ∃ e z, (matrixFlag f n).HasRoot α e ∧ (matrixFlag f
      n).HasRoot (-α) z ∧ ⁅e,z⁆ = h.val := by
  rcases ha with ⟨hα, e, _hb, hx, he⟩
  let x : f.Lie n := e
  have hx' : x ≠ 0 := hx
  have he' : ∀ H : matrixDiagonal f n, ⁅H.val, x⁆ = α H • x := he
  have hy := dagger_eigen (f := f) (n := n) (x := x) (α := α) he'
  let D : matrixDiagonal f n :=
    ⟨⁅x, dagger x⁆, opposite_bracket_diagonal (f := f) (n := n)
      (α := α) (x := x) (y := dagger x) he' hy⟩
  have hn : ⁅x, dagger x⁆ ≠ 0 :=
    root_bracket_ne_zero (f := f) (n := n) (α := α) (x := x) hα hx' he'
  have hD : α D ≠ 0 :=
    root_coroot_nonzero (f := f) (n := n) (α := α) (x := x) he' D rfl hn
  obtain ⟨h, z, hh, hz, hez, hbr⟩ :=
    normalize_opposite (f := f) (n := n) (x := x) (y := dagger x) (α := α)
      (root_dagger_nonzero (f := f) (n := n) (x := x) hx') hy D rfl hD
  exact ⟨h, hh, x, z, ⟨hx', he'⟩, ⟨hz, hez⟩, hbr⟩

end BMSZ.Theory.Paper.JAMS.Family
