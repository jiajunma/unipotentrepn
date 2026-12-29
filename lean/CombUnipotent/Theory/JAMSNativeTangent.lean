import CombUnipotent.Theory.JAMSNativeOperator

/-! # Identification of the real tangent Lie algebra on the defining space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator

theorem nativeOperator_mem_real {S : ClassicalGroup} (a : S.CoverData) (X : realLie a) :
    nativeOperator a X ∈ real S.space := by
  obtain ⟨A, hA, h⟩ := X.prop
  change (matrices S.space).symm X.val ∈ real S.space
  rw [← h]
  simpa using hA

theorem nativeOperator_tangentMatrix {S : ClassicalGroup} (a : S.CoverData) (X : real S.space) :
    nativeOperator a (tangentMatrix a X) = X.val := by
  change (matrices S.space).symm ((matrices S.space) X.val) = X.val
  exact (matrices S.space).symm_apply_apply X.val

theorem nativeOperator_injective {S : ClassicalGroup} (a : S.CoverData) :
    Function.Injective (nativeOperator a) := by
  intro X Y h
  apply Subtype.ext
  exact (matrices S.space).symm.injective h

theorem nativeOperator_smul {S : ClassicalGroup} (a : S.CoverData) (r : ℝ) (X : realLie a) :
    nativeOperator a (r • X) = r • nativeOperator a X := by
  change (matrices S.space).symm (r • X.val) = r • (matrices S.space).symm X.val
  exact map_smul (matrices S.space).symm r X.val

theorem nativeOperator_lie {S : ClassicalGroup} (a : S.CoverData) (X Y : realLie a) :
    nativeOperator a ⁅X,Y⁆ = ⁅nativeOperator a X,nativeOperator a Y⁆ := by
  change (matrices S.space).symm (X.val * Y.val - Y.val * X.val) =
    (matrices S.space).symm X.val * (matrices S.space).symm Y.val -
      (matrices S.space).symm Y.val * (matrices S.space).symm X.val
  simp only [map_sub, map_mul]

end BMSZ.Theory.Paper.JAMS.Family
