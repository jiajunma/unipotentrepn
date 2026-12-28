import CombUnipotent.Theory.GoodIntegralActualOrdinary
import CombUnipotent.Theory.WavefrontVerticalRegistered

/-! # The single-group character rules supply regularity for every selected expansion -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M)

open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)

abbrev flagGerms := germEntries b t h c (ordinaryTests b t h w).tests

/-- Both expansion lists have exactly the same indices. Local
integrability already required for the trace supplies the cutoff bound. -/
theorem flag_expansions_iff
    (hc : ∀ Q ∈ charactersAt b t h (ordinaryTests b t h w), Q.Valid) :
    (∀ R ∈ flagGerms b t h c w, R.Ordinary) ↔
    (∀ R ∈ flagGerms b t h c w, R.Expansions) := by
  constructor
  · intro a R hR
    obtain ⟨D,e⟩ := a R hR
    exact ⟨D,fun i hi ↦ ⟨(e i hi).1.expansion,(e i hi).2⟩⟩
  rintro a R ⟨u,q,r⟩
  let _ := u
  let _ := q
  exact ClassicalSystems.ordinary (w := w) (c := c)
    (fun Q hQ ↦ hc Q ⟨u,q,hQ⟩) (fun S hS ↦ a S ⟨u,q,hS⟩) R r

end BMSZ.Theory.GoodIntegral.Actual
