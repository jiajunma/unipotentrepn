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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open SiegelRegistered (reduced trim)
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

/-- The common input after either the matrix argument or the integral
quotient argument. No induction frame is part of this interface. -/
structure Assembly : Prop where
  compact : ∀ i, SiegelRegistered.endpoint (F i).problem →
    SiegelRegistered.EndpointData (F i).problem
  once : ∀ i, Once (base b hAtlas t h F i) (nativeFactors (base b hAtlas t h F i) (F i).u)

theorem Assembly.fixed (v : Assembly b hAtlas t h F) :
    FixedData (output b hAtlas t h F) (registered b hAtlas) (model b hAtlas t h F) := by
  refine rebase_once (forms b) (E := reduced (scope b hAtlas t h F)) (registered b hAtlas) (lie b t) (registered b hAtlas)
    (groups b t h) (fun {xs} p ↦ ⟨xs,p,rfl⟩) ?_
  intro xs x p hd
  let i : Index (forms b).stages := ⟨p,hd⟩
  exact ⟨row b hAtlas t h F i,scoped_at b hAtlas t h F i,(F i).k,(F i).u,
    comparison_of_endpoint b hAtlas t h F i (v.compact i),v.once i⟩

theorem Comparisons.assembly (r : Comparisons b hAtlas t h F) : Assembly b hAtlas t h F :=
  ⟨fun i e ↦ .inl (r.compact i e),fun i ↦ (r.induced i).once (base b hAtlas t h F i) (F i).u
    ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)⟩

end BMSZ.Theory.GoodIntegral.Actual
