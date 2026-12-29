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

end BMSZ.Theory.Paper.JAMS.Family
