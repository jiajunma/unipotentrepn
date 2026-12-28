import CombUnipotent.Theory.MixedBoundOrbitUpper

/-! # A compact-finite statement supplies the comparison on the Fréchet module -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (v : Realization S.toClassicalGroup S.dirs) (u : OrbitFrame S)
  (P : Central.Parameters D S) (Y : Smooth S) (L : Layers S.V Y.E)


/-- The ordinary one-sided associated variety statement for the
compact-finite module with a good filtration at this central character. -/
def CompactSaturation : Prop :=
  ∀ Y : Smooth S, Infinitesimal Y.d S.center.incl (S.center.character S.rows) →
    ∀ L : Layers S.V Y.E, Layers.Good u.P S.native.K.subtype Y.π L →
      ∀ I : TwoSidedIdeal S.R,
        (I : Set S.R) = algebraicAnn S.native.K.subtype Y.π Y.d →
          inClosure (variety v I)
            (complexSaturation S.space (Weak.matrices (A := S.toClassicalGroup) L))

theorem saturates (h : CompactSaturation v u) : SaturationTheorem v u := by
  intro X hc _ _ _ hz F hf
  exact h X hz F hf (Annihilator.ideal X.d) (dense X hc).symm

theorem from_compact (h : OrbitBounds S)
    (hb : ContainsDual v u P) (hs : CompactSaturation v u) : Estimates u P :=
  estimates_of_orbits v u P h hb (saturates v u hs)

end BMSZ.Theory.MixedBound
