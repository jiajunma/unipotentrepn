import CombUnipotent.Theory.GoodIntegralActualCatalog
import CombUnipotent.Theory.GoodIntegralActualBase

/-! # A single fixed-history calculation on the flags suffices -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

open SiegelRegistered (reduced trim)
variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

/-- Two geometric inputs. The first concerns only the rank-one
exception. The second is evaluated on a single history of the fixed
tower for all natural inducing characters. -/
structure Comparisons : Prop where
  compact : ∀ i, SiegelRegistered.endpoint (F i).problem →
    Nonempty (SiegelFourier.HC (F i).problem)
  induced : ∀ i, InducedInputs (base b t h F i) (F i).u

attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (trim (scope b t h F))]

set_option maxHeartbeats 600000 in
theorem fixed (e : Comparisons b t h F) :
    FixedData (output b t h F) (howe b t h F) (model b t h F) := by
  refine rebase (forms b) (listed b t h F) (registered b) (lie b t) (howe b t h F)
    (groups b t h) (fun {xs} p ↦ ⟨xs,p,rfl⟩) ?_
  intro xs x p hd
  let i : Index (forms b).stages := ⟨p,hd⟩
  exact ⟨row b t h F i,scoped_at b t h F i,(F i).k,(F i).u,
    comparison b t h F i (e.compact i),e.induced i⟩

end BMSZ.Theory.GoodIntegral.Actual
