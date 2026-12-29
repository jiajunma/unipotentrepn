import CombUnipotent.Analysis.NativeDouble
import CombUnipotent.Analysis.NativeStarIso
import CombUnipotent.Analysis.SymplecticTested

/-! # The star integral with the literal scalar quotient on the linear group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A} {B : Block.System A U R}
  (F : Doubling P B) {a b c} (I : F.d.ScalarIntegral F.standard a b c)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

abbrev scalarAction :=
  (Symplectic.target (F.d.linearOscillator F.standard)).onQuotient I

abbrev scalarStarTarget :=
  (QuotientDual.paired (Symplectic.target (F.d.linearOscillator F.standard)) I).starTarget
    B.j B.ι B.commute

/-- JAMS (7.3) on the actual left and right quotients of the scalar
lift. The input to the embedding of the reversed block is already
written in the coordinates of the original group. -/
abbrev ScalarStar (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (r : Seminorm ℂ (CompletedTensor E (_ ⧸ I.form.ker)))
    (s : Seminorm ℂ (CompletedTensor V (_ ⧸ I.form.flip.ker))) (d : ℝ) :=
  MatrixIntegral A.dg (coefficients π J)
    (fun g ↦ coefficients (F.scalarAction I) (Pairing.reduce I.form) (B.j g)) r s d

variable {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

theorem scalar_star_exists (hπ : ∀ x, Continuous fun g ↦ π g x)
    (h : ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J (F.scalarAction I) (Pairing.reduce I.form)) :
    ∃ r s d, 0 ≤ d ∧ Nonempty (F.ScalarStar I π J r s d) :=
  B.star A.dg hπ (integral_strong _ I) h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
