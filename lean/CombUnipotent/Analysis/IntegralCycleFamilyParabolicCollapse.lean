import CombUnipotent.Analysis.IntegralCycleFamilyParabolicFlag

/-! # Rank control after classical collapse -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ} {xs : DualPart}
  {P : Submodule ℂ V}
  (h : InducingFlag C T k xs P) (ht : T ∈ C.g) (hs : finrank ℂ V = xs.sum + 2*k)

include h ht hs

theorem InducingFlag.raw : Below T (beforeCollapse k xs) := by
  intro j
  match j with
  | 0 => rw [rank_zero,List.drop_zero,inserted_size,hs]
  | 1 =>
    obtain ⟨ha,hb⟩ := h.first_bounds ht
    rw [sum_split xs] at ha
    simp [beforeCollapse,inserted,Triple.cols]
    omega
  | 2 =>
    obtain ⟨ha,hb⟩ := h.second_bounds ht
    rw [sum_split xs] at ha
    simp [beforeCollapse,inserted,Triple.cols]
    omega
  | i+3 =>
    simpa only [beforeCollapse,inserted,Triple.cols,List.drop_succ_cons,List.drop_tail]
      using h.higher ht (i+1)

/-- The collapse inequality applies to every flag in the closed rank
locus, without an openness or exact middle rank hypothesis. -/
theorem InducingFlag.below {o : Bool} (he : C.ε = if o then 1 else -1)
    (hp : 0 < k) (hx : Parity o xs) : Below T (induce o k xs) := by
  have hc := nilpotent_columns (h.nilpotent ht)
  have hy := hc.size.trans hs
  have hdom := (dominates_iff_ranks ((inserted_size k xs).trans hy.symm)).mpr
    fun j ↦ (hc j) ▸ h.raw ht hs j
  have hcol := maximal_induce hp hx (hc.partition ht he).parity hy hdom
  intro j
  rw [hc]
  exact (dominates_iff_ranks ((induce_size o k xs hp).trans hy.symm)).mp hcol j

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
