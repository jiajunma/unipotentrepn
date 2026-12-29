import CombUnipotent.Howe.FiniteUnique
import CombUnipotent.Analysis.IntegralCycleFamilyReading

/-!
# The compact-finite modules of both factors on the given oscillator

The source and target characters are the powers attached to this pair.
The uniqueness statement includes the zero representation and arbitrary
actions of the deck transformation.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Cycle.Stabilizer Analysis.Symplectic

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem source_coordinates {π : A.G →* (E →L[ℂ] E)} (h : CasselmanWallach P.source π) :
    ∃! M : HC (ClassicalLift.source S A) (FinitePart A π),
      RealizesFinite P.source π M (FinitePart A π).subtype ∧ M.FiniteLength :=
  finite_coordinates P.source (actual_sheets P.dual P.model.howe).1
    (ClassicalLift.real_lifts P).1 h

theorem target_coordinates {π : S.G →* (E →L[ℂ] E)} (h : CasselmanWallach P.target π) :
    ∃! M : HC (ClassicalLift.target S A) (FinitePart S π),
      RealizesFinite P.target π M (FinitePart S π).subtype ∧ M.FiniteLength :=
  finite_coordinates P.target (actual_sheets P.dual P.model.howe).2
    (ClassicalLift.real_lifts P).2 h

theorem pair_squares (hd : A.sig.kind = S.sig.kind.dual) (h : S.space.IsHoweDual A.space) :
    VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
      A.space.gradingSignature S.space.gradingSignature := by
  have ha := FamilyBounds.valid A
  rw [hd] at ha
  have hs := FamilyBounds.valid S
  have hb := FamilyBounds.kind S
  have hh := Homogeneous.theta_vacua h hb ha hs
  have he (T : ClassicalGroup) :
      Two.imbalance T.sig = (T.space.gradingSignature.1 : ℤ) - T.space.gradingSignature.2 := by
    rw [T.native.matched.signature]
    rfl
  unfold ClassicalLift.source ClassicalLift.target FamilyBounds.src FamilyBounds.tgt
  rw [hd,he,he]
  exact hh.squares h hb ha hs

end BMSZ.AC
