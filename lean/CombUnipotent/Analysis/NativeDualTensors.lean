import CombUnipotent.Analysis.DoubleQuotient

/-! # Open quotient maps from the dual triple tensor in JAMS (7.8) -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}

variable [IsTopologicalAddGroup U] [IsTopologicalAddGroup V] [IsTopologicalAddGroup Z]
  [PolynormableSpace ℂ U] [PolynormableSpace ℂ V] [PolynormableSpace ℂ Z]
  [FirstCountableTopology U] [FirstCountableTopology V] [FirstCountableTopology Z]

namespace Iterations
variable (I : Iterations dh dg P Q D M N)

theorem open_left_dual : IsOpenMap I.fromLeftDual ∧ Function.Surjective I.fromLeftDual := by
  have : FirstCountableTopology (CompletedTensor U V) := CompletedTensor.first_countable
  have : PolynormableSpace ℂ (CompletedTensor U V) := CompletedTensor.polynormable
  exact CompletedTensor.map_open_surjective (I.source.projDual e) (ContinuousLinearMap.id ℂ Z)
    (I.source.form e).flip.ker.mkQ_surjective Function.surjective_id (I.source.form e).flip.ker.isOpenMap_mkQ
    (Homeomorph.refl _).isOpenMap

theorem open_right_dual : IsOpenMap I.fromRightDual ∧ Function.Surjective I.fromRightDual := by
  have : FirstCountableTopology (CompletedTensor V Z) := CompletedTensor.first_countable
  have : PolynormableSpace ℂ (CompletedTensor V Z) := CompletedTensor.polynormable
  obtain ⟨ho,hs⟩ :=
    CompletedTensor.map_open_surjective (ContinuousLinearMap.id ℂ U) (I.target.projDual i)
      Function.surjective_id (I.target.form i).flip.ker.mkQ_surjective (Homeomorph.refl _).isOpenMap
      (I.target.form i).flip.ker.isOpenMap_mkQ
  exact ⟨ho.comp CompletedTensor.assoc.isOpenMap,
    hs.comp CompletedTensor.assoc.surjective⟩

end Iterations
end BMSZ.Analysis
