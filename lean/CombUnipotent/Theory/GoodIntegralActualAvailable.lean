import CombUnipotent.Theory.GoodIntegralActualSources
import CombUnipotent.Theory.GoodIntegralFamilyHistory
import CombUnipotent.Theory.WavefrontFamilySelector

/-! # The actual section actions at rows with a preceding history -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

/-- Only indices with a preceding history need a comparison. -/
abbrev Available := {i : Index (forms b).stages // HasPrefix (base b hAtlas t h F i)}

variable (z : Available b hAtlas t h F)

abbrev NaturalAt := {ψ // (F z.val).u.frame.native.Natural ψ}

abbrev actions :=
  ChosenAction (base b hAtlas t h F z.val) (F z.val).u z.prop

abbrev supportShape :=
  let L := (forms b).stages
  let p := z.val.p
  momentDescent (p.program (L.labels p) (L.labels p.tail) z.val.hd).orbit
    ((L.obj p.tail).signs.1+(L.obj p.tail).signs.2)

/-- At every required character use any smooth induction frame
realizing the constructed sections. This supplies no support bound. -/
structure FrameChoices where
  label : ∀ z : Available b hAtlas t h F, NaturalAt b hAtlas t h F z → FrameLabel
  realizes : ∀ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
    FrameOn (onlyFrame (label z j)) (F z.val).u.split.flag
      (supportShape b hAtlas t h F z) (actions b hAtlas t h F z j)

/-- The actual real character cycles. Their values and any equality
between the cycles at distinct characters are left unspecified. -/
structure CharacterCycles where
  source : ∀ z : Available b hAtlas t h F, real_source (F z.val).u
  target : ∀ z : Available b hAtlas t h F, NaturalAt b hAtlas t h F z → real_target (F z.val).u

def MatrixAt : Prop :=
  ∀ j, MatrixSupport (base b hAtlas t h F z.val).Z (F z.val).u (actions b hAtlas t h F z j).τ

end BMSZ.Theory.GoodIntegral.Actual
