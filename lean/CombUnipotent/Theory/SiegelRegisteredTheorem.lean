import CombUnipotent.Theory.SiegelRegisteredData

/-! # Theorem 2.1 with all exceptional comparisons removed from the ledger -/

noncomputable section

namespace BMSZ.Theory.SiegelRegistered
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open GoodIntegral GoodCoinvariant GoodParameter GoodOscillator GoodDifferential
open DualPart Orbit Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
variable (D : LocalData) {M : Models}
attribute [local instance] assumptions
variable [LocalAssumptions (trim D)] (b : Catalog (reduced D) M)
  (r : M.Registered (reduced D)) (t : LieModels b)
open Directional WavefrontRow
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open _root_.ACResult Orbit.MYD

namespace Data
open GoodSiegel Directional WavefrontRow
variable {D b r t} (v : Data D b r t)
  {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} (w : GoodSiegel.Row v.openData.siegel q z)
  (hz : Counting.Form xs s z)

theorem theorem_2_1 :
    AllFlags v.openData.siegel ∧
    v.openData.siegel.Integrals v.openData.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz) (fun x ↦ w.integral (fromPieri q z x)) ∧
    ∀ {Y : Action (M.G s z)} (hy : Y ∈ (M.atlas s z).cw), Y.Simple →
      Genuine (group b q hz).base.native.defining (GoodSiegel.action b q hz Y) →
      ∀ {H : Type} [_root_.Group H] (A : (group b q hz).F.Action H)
        {I : TwoSidedIdeal (group b q hz).R}, Maximal (A.Admissible (evaluation b q hz)) I →
        I ≤ Annihilator.ideal (differential q hz v.geometry.smooth hy) →
        (∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
          w.integral (fromPieri q z i) Y) ∧ UnitaryLift.Unitarizable Y :=
  v.openData.theorem_2_1 w hz

end Data

end BMSZ.Theory.SiegelRegistered
