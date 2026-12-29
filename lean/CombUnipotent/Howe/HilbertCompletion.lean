import CombUnipotent.Howe.HilbertCofinal
import CombUnipotent.Howe.HilbertPair
import CombUnipotent.Howe.SourceDuality

/-!
# Hilbert completions of represented actions

The completion records a dense injection and the translation bound.
It involves neither a choice of smooth dual nor a differentiability
assumption on the Hilbert space.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary Analysis.OpenCell.Closure RallisRange.SourceNorms
open CompactJet
open scoped Classical InnerProductSpace

variable {S : ClassicalGroup} {d : S.CoverData} {X Y : Action S.G}

structure Completion (X : Action S.G) where
  H : Type
  [normed : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  j : X.V →L[ℂ] H
  injective : Function.Injective j
  dense : DenseRange j
  cost : ∃ m : ℕ, ∀ g x, ‖j (operators X g x)‖ ≤ (factor S g)^m * ‖j x‖

attribute [instance] Completion.normed Completion.ip Completion.complete

namespace Completion

variable (c : Completion (S := S) X) (a : CasselmanWallach d (operators X))

def act : S.G →* (c.H →L[ℂ] c.H) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  exact action c.dense (show ExactCost (operators X) (normA c.j) from c.cost)

theorem extends_act (g : S.G) (x : X.V) : c.act g (c.j x) = c.j (operators X g x) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  exact extends_action c.dense (show ExactCost (operators X) (normA c.j) from c.cost) g x

include a

theorem cofinal (p : Seminorm ℂ X.V) (hp : Continuous p) :
    ∃ (c : Completion (S := S) X) (C : ℝ), 0 < C ∧ ∀ x, p x ≤ C * ‖c.j x‖ := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  obtain ⟨Q,u,i,t,j,hj,hd,hc,C,hC,hb⟩ := cofinal_completion a p hp
  exact ⟨⟨Q,j,hj,hd,hc⟩,C,hC,hb⟩

theorem exists_completion : Nonempty (Completion (S := S) X) :=
  let ⟨c,_⟩ := cofinal a 0 continuous_const
  ⟨c⟩

theorem images (A : CartanAxes S.space S.sig) :
    locus c.act (axes d A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  exact original_locus c.injective c.dense c.cost a A

omit a in
theorem pair {B : Pairing X.V Y.V} (b : Contragredient d (operators X) (operators Y) B)
    (A : CartanAxes S.space S.sig) :
    ∃! v : Y.V →L⋆[ℂ] c.H, (∀ x y, B x y = ⟪v y,c.j x⟫_ℂ) ∧
      Function.Injective v ∧ DenseRange v ∧
      (∀ g y, inverseAdjoint c.act g (v y) = v (operators Y g y)) ∧
      locus c.act (axes d A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      locus (inverseAdjoint c.act) (axes d A) = Set.range v ∧
      locus (inverseAdjoint c.act) allLines = Set.range v := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  exact smooth_pair b c.injective c.dense c.cost A

theorem canonical (A : CartanAxes S.space S.sig) :
    ∃! v : a.smoothDual.V →L⋆[ℂ] c.H,
      (∀ x y, a.dualEvaluation x y = ⟪v y,c.j x⟫_ℂ) ∧
      Function.Injective v ∧ DenseRange v ∧
      (∀ g y, inverseAdjoint c.act g (v y) = v (operators a.smoothDual g y)) ∧
      locus c.act (axes d A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      locus (inverseAdjoint c.act) (axes d A) = Set.range v ∧
      locus (inverseAdjoint c.act) allLines = Set.range v :=
  c.pair a.dual_pairing A

end Completion
end BMSZ.Howe.HilbertOrbit
