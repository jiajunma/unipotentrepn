import CombUnipotent.Howe.HarishDerived
import CombUnipotent.Howe.HarishNeutral

/-! # The ordinary half-neutral Verma character on the original smooth space -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ys : DualPart} (p : Paint ys)

abbrev paintedSig := signature p.kind p.sign

theorem paint_length : (Neutral.values ys).length = (groupAt p.kind p.sign).sig.dim/2 := by
  have e := (GoodParameter.parameter p).rank
  rw [Center.point,List.length_map] at e
  rw [painted_signature]
  exact e

theorem painted_length : (Neutral.values ys).length = (paintedSig p).dim/2 := by
  have e := paint_length p
  change _ = (standardGroup (paintedSig p)).sig.dim/2 at e
  rw [standardGroup_sig] at e
  exact e

theorem native_index_eq {E : Type} [AddCommGroup E] [Module ℂ E]
    (δ : rowAlgebra p →ₐ[ℂ] Module.End ℂ E)
    (h : ∀ a : DefiningBasis (groupAt p.kind p.sign), Infinitesimal δ
      (definingCenter (atCover p) a).incl ((definingCenter (atCover p) a).character ys))
    {s : Signature} (he : (groupAt p.kind p.sign).sig = s)
    (a : Adaptation (groupAt p.kind p.sign).space s.dim (family s.kind))
    (z : (family s.kind).invariants s.dim) :
    δ ((matrixComparison (nativeModel (atCover p)) a).symm z.val) =
      algebraMap ℂ _ (classicalChar (family s.kind) s.dim (Neutral.values ys) (fixedElement z)) := by
  subst s
  rw [← neutral_value (signature_classicalSize _) _ (paint_length p) z]
  exact LinearMap.ext (h a z)

variable {b : BasisAt (paintedSig p)} (hb : Adapted b)
  {Y : Action (groupAt p.kind p.sign).G} (hw : CasselmanWallach (atCover p) (operators Y))

abbrev paintedInvariants := (family (paintedSig p).kind).invariants (paintedSig p).dim

def paintedCharacter :=
  classicalChar (family (paintedSig p).kind) (paintedSig p).dim (Neutral.values ys)

theorem paper_character_of
    (h : ∀ a : DefiningBasis (groupAt p.kind p.sign),
      Infinitesimal (actionDiff (atCover p) hw) (definingCenter (atCover p) a).incl
        ((definingCenter (atCover p) a).character ys))
    (z : paintedInvariants p) :
    classicalDerived hb (X := Y) hw.toSmoothModerate z.val =
      algebraMap ℂ _ (paintedCharacter p (fixedElement z)) := by
  rw [← paper_derived hb hw]
  exact native_index_eq p _ h (standardGroup_sig _) (columnBasis hb) z

def paintedKernel :=
  (family (paintedSig p).kind).kernel (paintedSig p).dim (Neutral.values ys)

theorem paper_kernel_of
    (h : ∀ z : paintedInvariants p, classicalDerived hb (X := Y) hw.toSmoothModerate z.val =
      algebraMap ℂ _ (paintedCharacter p (fixedElement z))) :
    paintedKernel p ⊆ annihilator (classicalDerived hb (X := Y) hw.toSmoothModerate) := by
  rw [paintedKernel,classical_kernel_character (signature_classicalSize _) (painted_length p)]
  rintro _ ⟨z,rfl,hz,he⟩ x
  change paintedCharacter p z = 0 at he
  have eq := h ⟨_,hz⟩
  rw [show fixedElement ⟨z.val,hz⟩ = z from rfl,he,map_zero] at eq
  exact DFunLike.congr_fun eq x

end BMSZ.Theory.Paper.Howe
