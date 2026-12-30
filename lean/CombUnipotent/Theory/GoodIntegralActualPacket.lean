import CombUnipotent.Theory.GoodIntegralActualFixed

/-! # The integral and Pieri enumeration on the original real groups -/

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
attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (SiegelRegistered.trim (scope b hAtlas t h F))]
open GoodSiegel _root_.ACResult

variable (e : Comparisons b hAtlas t h F)
  {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)}
  (w : GoodSiegel.Row (fixed b hAtlas t h F e).siegel q z)
  (hz : Counting.Form xs s z)

omit [LocalAssumptions (core D)] in
omit [LocalAssumptions (SiegelRegistered.trim (scope b hAtlas t h F))] in
theorem same_ideal :
    ideal (output b hAtlas t h F) q hz = ideal (underlying b) q hz := rfl

omit [LocalAssumptions (core D)] in
omit [LocalAssumptions (SiegelRegistered.trim (scope b hAtlas t h F))] in
theorem same_packet :
    Special (output b hAtlas t h F) q hz = Special (underlying b) q hz := rfl

theorem integrals :
    let v := fixed b hAtlas t h F e
    FixedFlags v.siegel ∧ v.siegel.IntegralCycles v.siegel.parabolic.registered.plan :=
  ⟨(fixed b hAtlas t h F e).all_flags,(fixed b hAtlas t h F e).integrals⟩

theorem packet :
    let v := fixed b hAtlas t h F e
    FixedFlags v.siegel ∧ v.siegel.IntegralCycles v.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special (underlying b) q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special (underlying b) q hz))) ∧
    Classifies (Special (underlying b) q hz)
      (fun x ↦ IntegralAt (M := OscillatorChoice.models b) (b := output b hAtlas t h F) w v.siegel.parabolic.registered.plan (fromPieri q z x)) :=
  (fixed b hAtlas t h F e).packet w hz

end BMSZ.Theory.GoodIntegral.Actual
