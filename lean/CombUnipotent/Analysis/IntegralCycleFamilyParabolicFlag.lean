import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionRow
import CombUnipotent.Orbit.LeviBound

/-! # The three rank bounds for a scalar parabolic induction -/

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

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ} {xs : DualPart}
  {P : Submodule ℂ V}

/-- A parabolic flag for a scalar general linear inducing character.
Only the ranks of the middle quotient are bounded. The middle operator
can lie on the boundary of its prescribed orbit. -/
structure InducingFlag (C : ClassicalSpace V) (T : Module.End ℂ V)
    (k : ℕ) (xs : DualPart) (P : Submodule ℂ V) : Prop where
  null : C.Null P
  dim : finrank ℂ P = k
  block : ∀ v ∈ P, T v = 0
  middle : ∀ j, Levi.residualRank C T P j ≤ (xs.drop j).sum

variable (h : InducingFlag C T k xs P) (ht : T ∈ C.g)

include h in
omit [FiniteDimensional ℂ V] in
theorem InducingFlag.vanish : P.map T = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨v,hv,rfl⟩
  exact h.block v hv

include h ht

theorem InducingFlag.first_bounds :
    powerRank T 1 ≤ xs.sum + k ∧ powerRank T 1 ≤ xs.tail.sum + 2*k := by
  have ha := (Levi.bound ht P 1 0 0).1
  have hb := (Levi.bound ht P 0 1 0).1
  have hc := h.middle 0
  have hd := h.middle 1
  rw [pow_one,h.vanish,finrank_bot] at ha
  rw [pow_zero,Module.End.one_eq_id,Submodule.map_id,h.dim] at ha hb
  change powerRank T 1 ≤ 0 + Levi.residualRank C T P 0 + k at ha
  change powerRank T 1 ≤ k + Levi.residualRank C T P 1 + k at hb
  rw [List.drop_zero] at hc
  rw [List.drop_one] at hd
  omega

theorem InducingFlag.second_bounds :
    powerRank T 2 ≤ xs.sum ∧ powerRank T 2 ≤ xs.tail.sum + k := by
  have ha := (Levi.bound ht P 1 0 1).1
  have hb := (Levi.bound ht P 1 1 0).1
  have hc := h.middle 0
  have hd := h.middle 1
  rw [pow_one,h.vanish,finrank_bot] at ha hb
  rw [pow_zero,Module.End.one_eq_id,Submodule.map_id,h.dim] at hb
  change powerRank T 2 ≤ 0 + Levi.residualRank C T P 0 at ha
  change powerRank T 2 ≤ 0 + Levi.residualRank C T P 1 + k at hb
  rw [zero_add] at ha hb
  rw [List.drop_zero] at hc
  rw [List.drop_one] at hd
  exact ⟨ha.trans hc,hb.trans (Nat.add_le_add_right hd _)⟩

theorem InducingFlag.higher (j : ℕ) : powerRank T (j+2) ≤ (xs.drop j).sum := by
  have ha := (Levi.bound ht P 1 j 1).1
  rw [show 1+(j+1) = j+2 by omega,pow_one,h.vanish,finrank_bot,zero_add,add_zero] at ha
  exact ha.trans (h.middle j)

theorem InducingFlag.nilpotent : T ^ (xs.length+2) = 0 := by
  have h₀ := h.higher ht xs.length
  rw [List.drop_length,List.sum_nil,Nat.le_zero] at h₀
  exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp h₀)

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
