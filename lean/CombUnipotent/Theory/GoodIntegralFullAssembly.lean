import CombUnipotent.Theory.GoodIntegralFullOnce
import CombUnipotent.Theory.GoodIntegralActualMain

/-! # Assemble fixed charts from one signed comparison per character -/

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

/-- The common input after either the matrix argument or the integral
quotient argument. No induction frame is part of this interface. -/
structure Assembly : Prop where
  compact : ∀ i, SiegelRegistered.endpoint (F i).problem →
    SiegelRegistered.EndpointData (F i).problem
  once : ∀ i, Once (base b t h F i) (nativeFactors (base b t h F i) (F i).u)

attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (trim (scope b t h F))]

theorem Assembly.fixed (v : Assembly b t h F) :
    FixedData (output b t h F) (howe b t h F) (model b t h F) := by
  refine rebase_once (forms b) (listed b t h F) (registered b) (lie b t) (howe b t h F)
    (groups b t h) (fun {xs} p ↦ ⟨xs,p,rfl⟩) ?_
  intro xs x p hd
  let i : Index (forms b).stages := ⟨p,hd⟩
  exact ⟨row b t h F i,scoped_at b t h F i,(F i).k,(F i).u,
    comparison_of_endpoint b t h F i (v.compact i),v.once i⟩

omit [LocalAssumptions (trim (scope b t h F))] in
theorem Comparisons.assembly (r : Comparisons b t h F) : Assembly b t h F :=
  ⟨fun i e ↦ .inl (r.compact i e),fun i ↦ (r.induced i).once (base b t h F i) (F i).u
    ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)⟩

end BMSZ.Theory.GoodIntegral.Actual
