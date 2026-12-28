import CombUnipotent.Theory.GoodIntegralActualScope

/-! # The canonical oscillator row has all required registrations -/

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

open SiegelRegistered

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (i : Index (forms b).stages)

theorem scoped_at :
    (row b t h F i).Scoped ((lie b t).model i.p) ((lie b t).model i.p.tail)
      ((lie b t).hc i.p.tail) (reduced (scope b t h F)) (continuousNeg b t h) :=
  ⟨OrbitAt.atRow (t := t) i,fun _ hX ↦ TransferAt.atRow (t := t) (h := h) (F := F) i hX⟩

def base := (row b t h F i).base ((lie b t).model i.p) ((lie b t).model i.p.tail)
  ((lie b t).hc i.p.tail) (scoped_at b t h F i)

theorem normalized_problem :
    (base b t h F i).problem (nativeFactors (base b t h F i) (F i).u) =
      (F i).problem := rfl

theorem comparison_of_endpoint
    (hc : endpoint (F i).problem → EndpointData (F i).problem) :
    Compared (base b t h F i) (F i).u := by
  refine ⟨(F i).normalized,rfl,?_⟩
  change (F i).problem ∈ (reduced (scope b t h F)).siegel
  rw [reduced_mem]
  split
  · exact hc ‹_›
  exact ⟨i,rfl⟩

theorem comparison
    (hc : endpoint (F i).problem → Nonempty (SiegelFourier.HC (F i).problem)) :
    Compared (base b t h F i) (F i).u :=
  comparison_of_endpoint b t h F i (fun e ↦ .inl (hc e))

end BMSZ.Theory.GoodIntegral.Actual
