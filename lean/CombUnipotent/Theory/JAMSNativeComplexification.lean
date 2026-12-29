import CombUnipotent.Theory.JAMSNativeTangent
import CombUnipotent.Theory.JAMSRealFormParts

/-! # The two real tangents of an infinitesimal isometry -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator

theorem native_parts_unique {S : ClassicalGroup} (a : S.CoverData) {X Y U W : realLie a} (e :
    nativeOperator a X + Complex.I • nativeOperator a Y = nativeOperator a U + Complex.I •
    nativeOperator a W) :
    X = U ∧ Y = W := by
  obtain ⟨hX, hY⟩ := real_parts_inj S.space (nativeOperator_mem_real a X) (nativeOperator_mem_real a Y) (nativeOperator_mem_real a U) (nativeOperator_mem_real a W) e
  exact ⟨nativeOperator_injective a hX, nativeOperator_injective a hY⟩

theorem native_parts_exists {S : ClassicalGroup} (a : S.CoverData) {A : Module.End ℂ S.V} (ha : A ∈
    S.space.g) :
    ∃ X Y : realLie a, nativeOperator a X + Complex.I • nativeOperator a Y = A := by
  refine ⟨tangentMatrix a ⟨_, real_half_sum S.space ha⟩,
    tangentMatrix a ⟨_, real_half_difference S.space ha⟩, ?_⟩
  rw [nativeOperator_tangentMatrix, nativeOperator_tangentMatrix]
  exact half_sum_difference S.space A

end BMSZ.Theory.Paper.JAMS.Family
