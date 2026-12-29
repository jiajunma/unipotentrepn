import CombUnipotent.Howe.VacuumSheets
import CombUnipotent.Analysis.ThetaScalarMatrix

/-!
# Real points of the common family cover

The projection is faithful on linear groups. On a metaplectic
group the second coordinate records the actual compact root. Its
continuity on the prescribed covers follows from the Gaussian.
-/

noncomputable section
namespace BMSZ.AC.ClassicalLift
open Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment PolynomialImage
open Analysis.Symplectic Cycle.Stabilizer Cycle.Stabilizer.FamilyBounds

variable {S A : ClassicalGroup}

theorem compactLift_injective (d : S.CoverData) :
    Function.Injective (compactLift d.standard.line) := by
  intro x y h
  have hm : S.native.defining.data.rep x.val = S.native.defining.data.rep y.val :=
    Subtype.ext (congrArg (fun z : Points S ↦ z.val.1.val) h)
  by_cases he : S.sig.kind = .M
  · let m := d.standard.mp he
    apply m.equiv.injective
    apply Subtype.ext
    apply Prod.ext
    · exact (m.over x).trans (hm.trans (m.over y).symm)
    apply Units.ext
    have ht := congrArg (fun z : Points S ↦ z.val.2.val) h
    change (if S.sig.kind = .M then d.standard.line.value x else 1) =
      (if S.sig.kind = .M then d.standard.line.value y else 1) at ht
    simp only [if_pos he,Two.Standard.line,Two.CompactLine.canonical,dif_pos he] at ht
    change m.root x = m.root y at ht
    rw [m.root_apply x x.prop,m.root_apply y y.prop] at ht
    exact ht
  exact Subtype.ext (d.standard.faithful he hm)

theorem real_lifts (P : ClassicalGroup.SchrödingerPair S A) :
    RealMatrix (source S A) (compactLift P.source.standard.line) ∧
    RealMatrix (target S A) (compactLift P.target.standard.line) := by
  exact ⟨P.real_source,⟨covers P.target.standard.line _,fun k ↦ k.prop,
    (Weak.real_shared P.target).continuous,P.continuous_targetCharacter⟩⟩

end BMSZ.AC.ClassicalLift
