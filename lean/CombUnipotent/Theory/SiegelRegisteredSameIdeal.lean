import CombUnipotent.Theory.SiegelRegisteredTheorem

/-! # The same stable ideal and special packet for the original real forms -/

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
variable [LocalAssumptions (trim D)] (b : Catalog (trim D) M)
  (r : M.Registered) (t : LieModels b)
open Directional WavefrontRow
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open _root_.ACResult Orbit.MYD

variable {xs : DualPart} {s : Kind} {z : Signs}
  (q : DualOrbit xs (root s)) (hz : Counting.Form xs s z)

omit [LocalAssumptions (trim D)] in
theorem same_ideal : GoodSiegel.ideal (catalog D b) q hz = GoodSiegel.ideal b q hz := rfl

omit [LocalAssumptions (trim D)] in
theorem same_special : GoodSiegel.Special (catalog D b) q hz = GoodSiegel.Special b q hz := rfl

/-- Original group, Howe and infinitesimal data over the trimmed ledger. -/
abbrev ModelsOnFlags := Data D (catalog D b) r (lie D t)

open GoodSiegel

variable {D b r t q} (v : ModelsOnFlags D b r t)
  (w : GoodSiegel.Row v.openData.siegel q z)

theorem original_packet :
    AllFlags v.openData.siegel ∧
    v.openData.siegel.Integrals v.openData.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz) (fun i ↦ w.integral (fromPieri q z i)) :=
  v.openData.packet w hz

omit [LocalAssumptions (trim D)] in
theorem original_categories (v : ModelsOnFlags D b r t) : b.Categories := by
  intro s z h
  obtain ⟨p,c,e,f,d,l,u⟩ := v.geometry.smooth s z h
  exact ⟨p,c,e,f,d,l,u⟩

theorem original_action
    {Y : Action (M.G s z)} (hy : Y ∈ (M.atlas s z).cw) (hs : Y.Simple)
    (hg : Genuine (group b q hz).base.native.defining (GoodSiegel.action b q hz Y))
    {H : Type} [_root_.Group H] (A : (group b q hz).F.Action H)
    {I : TwoSidedIdeal (group b q hz).R} (hm : Maximal (A.Admissible (evaluation b q hz)) I)
    (hi : I ≤ Annihilator.ideal (differential q hz (original_categories v) hy)) :
    (∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
      w.integral (fromPieri q z i) Y) ∧ UnitaryLift.Unitarizable Y :=
  w.theorem_2_1_at_ideal hz hy hs hg A hm hi

end BMSZ.Theory.SiegelRegistered
