import CombUnipotent.Theory.SectionFlagAction

/-! # Twist parabolic induction by acting just on the smaller group -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

open GoodTower (twist)
open Analysis.OpenCell.Compact (Direction)

variable {B : Action M} {X X' : Action H} {Y Y' : Action G} {δ : G →* ℂ} {χ : H →* ℂ}

/-- Two full normalized inductions for the same real parabolic,
with the action of the smaller group on the middle subquotient. -/
structure Pair (B : Action M) (X X' : Action H) (Y Y' : Action G)
    (δ : G →* ℂ) (χ : H →* ℂ) where
  [top : TopologicalSpace G]
  Q : Subgroup G
  K : Subgroup G
  [meas : MeasurableSpace K]
  dk : Measure K
  A : Decomposition Q dk
  S : Sections A (tensor B X) Y
  S' : Sections A (tensor B X') Y'
  agree : ∀ q, S'.levi q = S.levi q
  flag : FlagAction Q (fun q ↦ (S.levi q).2) δ χ
  Z : Set (ℝ → G)
  dirs : ∀ d ∈ Z, Direction d
  orig : Full S Z
  other : Full S' Z
  cont : Continuous δ

theorem Pair.intertwiner (a : Pair B X X' Y Y' δ χ) (m : CharacterIso X X' χ) :
    Nonempty (Action.Match (twist δ Y) Y') := by
  let := a.top
  let := a.meas
  let c : Change a.S a.S' δ := {
    e := onSecond B m.e
    comm q x := by
      rw [a.agree,a.flag.residual]
      exact onSecond_action B m.e _ _ _ _ (m.comm _) x }
  exact c.equivalence a.orig a.other a.cont a.flag.quadratic a.dirs

end SmoothInduction

end BMSZ.Theory
