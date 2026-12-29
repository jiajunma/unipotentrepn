import CombUnipotent.Theory.JAMSPathOperator

/-! # The infinitesimal operator under conjugation, scaling and translation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped ContDiff

theorem path_operator_conjugate {G : Type} [Group G] {X : Action G} {c : ℝ → G} {D : X.V →L[ℂ] X.V}
    (hD : PathOperator X c D) (g : G) :
    PathOperator X (fun t ↦ g * c t * g⁻¹) ((operators X g).comp (D.comp (operators X g⁻¹))) := by
  intro v L
  simp only [map_mul]
  exact hD (operators X g⁻¹ v) (L.comp (operators X g))

end BMSZ.Theory.Paper.JAMS.Family
