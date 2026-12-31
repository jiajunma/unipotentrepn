import CombUnipotent.Theory.DufloPullback
import CombUnipotent.Theory.GoodOscillatorChartDuflo
import CombUnipotent.Theory.GoodParameterStage
import CombUnipotent.Theory.MixedParameterStage
import CombUnipotent.Theory.TypeAPacketRegular

/-! # The ideals used by the good, mixed and type A stages in actual coordinates -/

noncomputable section

namespace BMSZ.Theory
open BMSZ BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Orbit
open GoodOscillator GoodParameter GoodCoinvariant
open Paper.JAMS Paper.JAMS.Family
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1400000

namespace Central.Parameters
variable {D : LocalData} {S : Stage} (P : Parameters D S)

/-- Coordinates on the original defining space followed by an adapted basis. -/
def toMatrix := P.presentation.trans (groupEnveloping S.toClassicalGroup)

/-- The pullback uses the full center of the prescribed matrix algebra. -/
def fromMatrix (χ : TypeAPacket.Character S.R) : TwoSidedIdeal S.R :=
  P.toMatrix.toRingEquiv.mapTwoSidedIdeal.symm
    (TypeAPacket.maximal (Family.duflo (family S.sig.kind) S.sig.dim)
      (pullCharacter P.toMatrix.symm χ))

theorem left_matrix : P.left = P.fromMatrix P.χ :=
  TypeAPacket.full_pullback P.toMatrix (Family.duflo _ _) P.duflo P.χ

theorem right_matrix : P.right = P.fromMatrix (P.F.other P.χ) :=
  TypeAPacket.full_pullback P.toMatrix (Family.duflo _ _) P.duflo _

theorem core_matrix : P.ideal = P.fromMatrix P.χ ⊓ P.fromMatrix (P.F.other P.χ) :=
  TypeAPacket.core_pullback P.toMatrix (Family.duflo _ _) P.F P.duflo P.χ

theorem singular_matrix (h : P.χ P.F.w = 0) : P.ideal = P.fromMatrix P.χ :=
  (P.equal h).trans P.left_matrix

theorem distinct_matrix (h : P.χ P.F.w ≠ 0) :
    P.fromMatrix P.χ ≠ P.fromMatrix (P.F.other P.χ) := by
  rw [← P.left_matrix,← P.right_matrix]
  exact P.different h

end Central.Parameters

variable {D : LocalData} {M : Models}

namespace GoodOscillator.AtGroup
variable {s : Kind} {z : Signs} {f : RealForm D M s z} (u : AtGroup f)

/-- The complexified oscillator supplies a presentation before evaluating a character. -/
def presented : RealForm D M s z :=
  { f with presentation := Paper.Howe.complexChart u.realization }

theorem presented_character (l : List ℂ) (h : l.length = f.base.sig.dim / 2) :
    u.presented.hc l h = f.hc l h := rfl

theorem presented_maximal (χ : TypeAPacket.Character f.R) :
    TypeAPacket.maximal u.presented.duflo χ = TypeAPacket.maximal f.duflo χ := rfl

/-- Equality on ideals holds even if the supplied and oscillator coordinates differ. -/
theorem matrix_comparison (χ : TypeAPacket.Character f.R) :
    (f.presentation.trans (groupEnveloping f.base)).toRingEquiv.mapTwoSidedIdeal.symm
      (TypeAPacket.maximal (Family.duflo (family f.base.sig.kind) f.base.sig.dim)
        (pullCharacter (f.presentation.trans (groupEnveloping f.base)).symm χ)) =
    u.realization.matrix_model.toRingEquiv.mapTwoSidedIdeal.symm
      (TypeAPacket.maximal (Family.duflo (family f.base.sig.kind) f.base.sig.dim)
        (pullCharacter u.realization.matrix_model.symm χ)) :=
  TypeAPacket.same_pullback (f.presentation.trans (groupEnveloping f.base))
    (Family.duflo _ _) u.realization.matrix_model (Family.duflo _ _) χ

end GoodOscillator.AtGroup

/-- The selected ideal at a good parameter, using the actual oscillator chart. -/
theorem GoodParameter.Catalog.stage_matrix (b : Catalog D M) (k : Parameter)
    (u : AtGroup (b.realForm k)) :
    (b.stage k).ideal =
      (u.realization.matrix_model.toRingEquiv.mapTwoSidedIdeal.symm
        (TypeAPacket.maximal (Family.duflo (family (b.realForm k).base.sig.kind)
          (b.realForm k).base.sig.dim)
          (pullCharacter u.realization.matrix_model.symm (b.character k))) :
          Set (b.realForm k).R) := by
  exact congrArg (fun I : TwoSidedIdeal (b.realForm k).R ↦ (I : Set (b.realForm k).R))
    (u.realization.real_maximal (b.realForm k).duflo (b.character k))

namespace MixedParameter
variable (b : Catalog D M) (k : Key) (u : AtGroup (model b k))

/-- Keep the orientation in the character itself, on the same matrix chart. -/
def chartIdeal (flip : Bool) : TwoSidedIdeal (model b k).R :=
  u.realization.matrix_model.toRingEquiv.mapTwoSidedIdeal.symm
    (TypeAPacket.maximal (Family.duflo (family (model b k).base.sig.kind)
      (model b k).base.sig.dim)
      (pullCharacter u.realization.matrix_model.symm (character b k flip)))

theorem full_matrix (flip : Bool) :
    TypeAPacket.maximal (model b k).duflo (character b k flip) = chartIdeal b k u flip :=
  u.realization.real_maximal _ _

/-- The ordinary branch keeps both extensions. The oriented branch keeps the chosen one. -/
theorem stage_matrix (flip : Bool) :
    ideal b k flip = if Counting.Exceptional k.xs k.s then chartIdeal b k u flip
      else chartIdeal b k u flip ⊓ chartIdeal b k u (!flip) := by
  unfold ideal
  split
  · exact full_matrix b k u flip
  · rw [Central.Extension.core,← flip_character,full_matrix b k u,full_matrix b k u]

theorem opposite_matrix (hn : ¬Counting.Exceptional k.xs k.s) (flip : Bool) :
    ideal b k (!flip) = ideal b k flip := by
  unfold ideal
  simp only [ite_eq_right hn,Central.Extension.core,flip_character,Central.Extension.twice]
  exact inf_comm _ _

end MixedParameter

theorem TypeAPacket.Frame.ideal_matrix {G : Type} [Group G] {n : ℕ}
    (F : TypeAPacket.Frame G n) (xs : DualPart) :
    F.ideal xs = F.presentation.toRingEquiv.mapTwoSidedIdeal.symm
      (TypeAPacket.maximal (Family.duflo .linear n)
        (pullCharacter F.presentation.symm (F.character xs))) :=
  TypeAPacket.full_pullback F.presentation (Family.duflo .linear n) F.duflo _

end BMSZ.Theory
