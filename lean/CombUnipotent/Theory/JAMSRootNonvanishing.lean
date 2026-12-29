import CombUnipotent.Theory.JAMSRootTrace

/-! # Nonvanishing of the bracket and the root on its opposite bracket -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module

theorem root_coroot_nonzero {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x :
    f.Lie n} (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x) (H : matrixDiagonal f n) (hH :
    ⁅x,dagger x⁆ = H.val) (hne : ⁅x,dagger x⁆ ≠ 0) :
    α H ≠ 0 := by
  intro hα
  have hbr : ⁅H.val, x⁆ = 0 := by
    rw [he H, hα, zero_smul]
  have htr : (H.val.val * (⁅x, dagger x⁆ : f.Lie n).val).trace = 0 := by
    simpa [hbr] using (trace_root_bracket H.val x)
  apply hne
  apply Subtype.ext
  apply trace_pair_detects_zero
  rw [root_bracket_hermitian x]
  rw [← hH] at htr
  exact htr

theorem root_bracket_ne_zero {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x :
    f.Lie n} (ha : α ≠ 0) (hx : x ≠ 0) (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x) :
    ⁅x,dagger x⁆ ≠ 0 := by
  intro hz
  apply ha
  apply LinearMap.ext
  intro H
  have h := trace_root_bracket H.val x
  rw [hz, he H] at h
  change (H.val.val * (0 : Mat n)).trace = ((α H • x.val) * x.valᴴ).trace at h
  rw [mul_zero, Matrix.trace_zero, smul_mul_assoc, Matrix.trace_smul] at h
  have hmul : α H * (x.val * x.valᴴ).trace = 0 := by
    simpa only [smul_eq_mul] using h.symm
  exact (mul_eq_zero.mp hmul).resolve_right (root_square_nonzero hx)

end BMSZ.Theory.Paper.JAMS.Family
