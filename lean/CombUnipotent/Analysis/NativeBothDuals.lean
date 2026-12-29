import CombUnipotent.Analysis.NativeOrderPairs

/-! # The given smooth dual in both successive radical quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg
open Two ActualMargins
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A}
  {B : Block.System A U R} (F : Doubling P B)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {γ : UnitaryCharacter A.G} {μ ε : ℝ}
  (b : Contragredient P.source π σ J)

variable (Z : F.d.Integrals γ π J μ)

/-- The two smooth contragredient pairs in the order starting with the
given source. Each right quotient uses its original integrated pairing. -/
def IteratedDuals : Prop :=
  Contragredient P.target ((Symplectic.target F.d.first).onQuotient (Z.I.source.step 1))
    ((Symplectic.target F.d.first).onRight (Z.I.source.step 1))
    (Pairing.reduce (Z.I.source.form 1)) ∧
  Contragredient B.target ((Symplectic.target F.d.second).onQuotient Z.I.left)
    ((Symplectic.target F.d.second).onRight Z.I.left) (Pairing.reduce Z.I.left.form)

include b in
theorem iterated_duals : F.IteratedDuals Z := by
  have := b.right.poly
  have a := (F.d.startPair F.standard).integral_contragredient (Z.I.source.step 1) (b.twist γ)
  exact ⟨a,(F.d.finishPair F.standard).integral_of_coefficient Z.I.left a Z.coefficient⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
