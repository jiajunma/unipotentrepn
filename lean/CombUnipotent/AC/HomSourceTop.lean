import CombUnipotent.AC.HomRightTop
import CombUnipotent.AC.HomTargetLinear
import CombUnipotent.AC.HomTraceExpansion
import CombUnipotent.AC.HomTraceSelection
import CombUnipotent.AC.HomMomentPull
import CombUnipotent.AC.HomDoubleRemainder

/-! # The trace-dual operator on the smaller side -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Changing the sign of the smaller generator gives the positive input pullback in every degree. -/
theorem right_top {N n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
    (s : Fin N → Bool) (t : Fin n → Bool) (u : Coordinate (AxisSpace n))
    {d : ℕ} (p : Slot (Sites N n) d) :
  totalDegree (-(rightMap b (letters_ccr (polarize b (sameSign s t))) (traceWord u) p.val) -
        quadratic (toLarge s t) (toSmall s t) u * p.val) ≤ d := by
  rw [trace_action (rightMap b (letters_ccr (polarize b (sameSign s t)))) u p.val, source_linear s t u]
  simp only [← Finset.sum_neg_distrib, ← smul_neg]
  exact double_remainder p.val
    (fun i j ↦ -(rightMap b (letters_ccr (polarize b (sameSign s t))) (generator i j) p.val))
    (sourceEntry s t) (coefficient u) (fun i j ↦ right_unit_top b s t i j p)

/-- The input creation polynomial is homogeneous of degree two. -/
theorem source_quadratic {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (a c : Fin n) :
  IsHomogeneous (sourceEntry s t a c) 2 := by
  apply (mem_homogeneousSubmodule 2 _).mp
  unfold sourceEntry
  apply Submodule.sum_mem
  intro i hi
  exact (mem_homogeneousSubmodule 2 _).mpr (site_degree _ (i, c) (i, a))

end BMSZ.AC.TypeA.HomSymbol
