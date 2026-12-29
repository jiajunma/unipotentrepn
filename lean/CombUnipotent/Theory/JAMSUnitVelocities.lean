import CombUnipotent.Theory.JAMSUnitColumns

/-! # Velocity hypotheses for units and their two actual matrix actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology
open scoped Matrix.Norms.Operator

theorem units_continuous (M : Type) [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] :
    Continuous (Units.coeHom M) := by
  change Continuous (fun u : Units M => (u : M))
  exact Units.continuous_val

theorem units_finite_kernel (M : Type) [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] :
    {g | Units.coeHom M g = 1}.Finite := by
  apply (Set.finite_singleton (1 : Mˣ)).subset
  intro g hg
  apply Set.mem_singleton_iff.mpr
  apply Units.ext
  exact hg

theorem units_exponentials (M : Type) [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] :
    Exponentials (Units.coeHom M) (⊤ : Submodule ℝ M) := by
  letI : CompleteSpace M := FiniteDimensional.completeSpace ℝ M
  intro X
  exact ⟨fun t : ℝ ↦ realUnitExp (t • X.val), real_line X.val, fun t ↦ rfl⟩

theorem top_column_pair {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] {n :
    ℕ} (r : M →ₗ[ℝ] Mat n) (hp : Function.Bijective (fun p : M × M ↦ r p.1 + Complex.I • r p.2)) :
    Function.Bijective (fun p : (⊤ : Submodule ℝ M) × (⊤ : Submodule ℝ M) ↦ r p.1.val +
      Complex.I • r p.2.val) := by
  constructor
  · intro x y hxy
    have hval : (x.1.val, x.2.val) = (y.1.val, y.2.val) := by
      apply hp.1
      exact hxy
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hval
    · apply Subtype.ext
      exact congrArg Prod.snd hval
  · intro z
    obtain ⟨p, hp'⟩ := hp.2 z
    refine ⟨(⟨p.1, Submodule.mem_top⟩, ⟨p.2, Submodule.mem_top⟩), ?_⟩
    exact hp'

theorem real_matrix_columns {n : ℕ} (g : RealGL n) :
    realMatrix g = realMatrixColumns n g.val := by
  rfl

theorem quaternion_matrix_columns {n : ℕ} (g : QuaternionGL n) :
    quaternionMatrix g = quaternionMatrixColumns n g.val := by
  rfl

end BMSZ.Theory.Paper.JAMS.Family
