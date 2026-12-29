import CombUnipotent.Howe.VacuumColumn
import CombUnipotent.Analysis.ThetaScalarLift

/-!
# The vacuum column for every normalized classical pair

The compact averages reproduce the same vacuum vector on both sides.
The column uses the zero subspace for the lower degrees.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.GoodCoinvariant Symplectic Heisenberg BMSZ.Howe
open BMSZ.Analysis.SectionTen.Moment VacuumCriterion
attribute [local instance] dk_compact dk_count dk_open dk_finite dk_right Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem vacuum_column :
    ∃ C : P.howePair.Column ⊥, P.CompactColumn C ∧ C.v = Vacuum.vector P.dim := by
  obtain ⟨p,κ,hp,ht,hc,hf,he⟩ := P.vacuum_spans.1.column A.dk P.continuous_sourceCharacter
    P.sourceStrong P.character_action (fun k g w ↦ (Symplectic.commutes P.ω g k.val w).symm)
  obtain ⟨q,η,hq,hs,hc',_,he'⟩ := P.vacuum_spans.2.column S.dk P.continuous_targetCharacter
    P.targetStrong P.target_character_action (fun k h w ↦ Symplectic.commutes P.ω k.val h w)
  refine ⟨⟨Vacuum.vector P.dim,p.toLinearMap,q.toLinearMap,hp,hq,?_,?_⟩,
    ⟨⟨κ,hc,hf,he⟩,⟨η,hc',he'⟩⟩,rfl⟩
  · rw [bot_sup_eq]
    exact ht
  rw [bot_sup_eq]
  exact hs

/-- The inverse character occurs because the source is a tensor factor. -/
def HasVacuumType {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (π : A.G →* (X →L[ℂ] X)) : Prop :=
  ∃ x : X, x ≠ 0 ∧ ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
