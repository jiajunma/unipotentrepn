import CombUnipotent.Theory.SiegelFourierKernel

/-! # The grading determinant is a continuous unitary character on the compact group -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  (hc : s = .Cstar) (hk : xs.sum = 2) (F : Family A U R s xs q)

include F hc hk

theorem vacuum : ∃ i, ∀ a : R.native.K,
    SiegelRankOne.det R a = SiegelSeed.vacuum (F.d i) a.val := by
  obtain ⟨i,hi⟩ := (SiegelRankOne.bijective hc hk).2 true
  refine ⟨i,fun a ↦ ?_⟩
  rw [SiegelSeed.compact_value _ (F.phase i) a.prop,
    (F.phase i).large.standard.line.det (.inr (SiegelRankOne.large hc i F)) _ a.prop,
    SiegelRankOne.signed hc hk,hi,show SiegelRankOne.sign true = 1 from rfl,zpow_one]
  rfl

def character (hc : s = .Cstar) (hk : xs.sum = 2) (F : Family A U R s xs q) :
    R.native.K →* ℂ where
  toFun := SiegelRankOne.det R
  map_one' := by
    obtain ⟨i,hi⟩ := vacuum hc hk F
    exact (hi 1).trans (SiegelSeed.vacuum_one _)
  map_mul' a b := by
    obtain ⟨i,hi⟩ := vacuum hc hk F
    rw [hi,hi,hi]
    exact SiegelSeed.vacuum_left _ a.prop _

theorem continuous : Continuous (character hc hk F) := by
  obtain ⟨i,hi⟩ := vacuum hc hk F
  change Continuous (SiegelRankOne.det R)
  rw [funext hi]
  exact (SiegelSeed.vacuum_continuous _).comp continuous_subtypeVal

theorem unitary (a : R.native.K) : ‖character hc hk F a‖ = 1 := by
  obtain ⟨i,hi⟩ := vacuum hc hk F
  change ‖SiegelRankOne.det R a‖ = 1
  rw [hi]
  exact SiegelSeed.vacuum_unit _ a.prop

end BMSZ.Theory.SiegelFourier
