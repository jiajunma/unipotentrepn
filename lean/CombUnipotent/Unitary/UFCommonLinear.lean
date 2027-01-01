import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFReadOrbit
import CombUnipotent.Unitary.UFReadAction
import CombUnipotent.Unitary.UFColumnHom
import CombUnipotent.Unitary.UFPeakPower
import CombUnipotent.Unitary.UFActionTest
import CombUnipotent.Unitary.UFHeightInvariant
import CombUnipotent.Unitary.UFMeanReal
import CombUnipotent.Unitary.UFAppliedAlternative
import CombUnipotent.Unitary.UFAppliedRadius
import CombUnipotent.Unitary.UFTestScalar
import CombUnipotent.Unitary.UFTestTriangle

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- With the vector column held fixed evaluation is complex linear in the scalar column. -/
theorem column_common_linear (x : PiLp 2 (fun _ : I => V)) : ∃ B : (I → ℂ) →ₗ[ℂ] V, ∀ v, B v = hilbertRead v x := by
  refine ⟨{ toFun := fun v => hilbertRead v x, map_add' := ?_, map_smul' := ?_ }, fun v => rfl⟩
  · intro v w
    simp only [hilbertRead, columnEvaluate, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · intro c v
    simp only [hilbertRead, columnEvaluate, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, mul_smul]

end BMSZ.Theory.Paper.JAMS
