import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedCanonical

/-! # Additivity of the canonical extension on exact sequences -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

theorem canonical_restrict (a : Admitted R A) (h : BoundedCharacter R A) :
    ((canonical R).trace A).comp (restrict R) = trace a :=
  ((canonical_distribution h).restrict_eq a).trans (trace_of a)

theorem bounded_extension {C : Theory.Action R.G} (a : BoundedCharacter R A)
    (b : Admitted R B) (c : BoundedCharacter R C) (s : UnitaryLift.ShortExact A B C) :
    BoundedCharacter R B := by
  obtain ⟨a,h⟩ := a
  obtain ⟨c,g⟩ := c
  have e : (h.extend + g.extend).comp (restrict R) = trace b := by
    rw [LinearMap.add_comp,h.extend_restrict,g.extend_restrict,trace_short a b c s]
  exact ⟨b,e ▸ (h.extend_bounded.add g.extend_bounded).finiteBound⟩

theorem canonical_additive (R : ClassicalGroup) : (canonical R).space.Additive := by
  constructor
  · intro A h hz
    obtain ⟨a,h⟩ := (show BoundedCharacter R A from h)
    apply (canonical_distribution ⟨a,h⟩).bounded.detect
    exact (canonical_restrict a ⟨a,h⟩).trans (trace_zero a hz)
  intro A ha B hb C hc s
  obtain ⟨a,h⟩ := (show BoundedCharacter R A from ha)
  obtain ⟨b,g⟩ := (show BoundedCharacter R B from hb)
  obtain ⟨c,u⟩ := (show BoundedCharacter R C from hc)
  change (canonical R).trace B = (canonical R).trace A + (canonical R).trace C
  rw [canonical_trace a h,canonical_trace b g,canonical_trace c u]
  apply g.extend_bounded.ext (h.extend_bounded.add u.extend_bounded)
  rw [LinearMap.add_comp,h.extend_restrict,g.extend_restrict,u.extend_restrict,trace_short a b c s]

theorem canonical_independent (hi : (characters R).Independent) :
    (canonical R).space.Independent := by
  intro I π h s e
  let a (i : I) := (show BoundedCharacter R (π i) from h i).choose
  rw [linearIndependent_iff']
  intro S z hz
  apply (linearIndependent_iff'.mp (hi I π a s e)) S z
  let P : ((canonical R).space.test →ₗ[ℂ] ℂ) →ₗ[ℂ] ((characters R).test →ₗ[ℂ] ℂ) :=
    ⟨⟨fun t ↦ t.comp (restrict R),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  have he (i) : P (((canonical R).space.trace ∘ π) i) = ((characters R).trace ∘ π) i :=
    (canonical_distribution (R := R) (A := π i) (h i)).restrict_eq (a i)
  have H := congrArg P hz
  rw [map_sum,map_zero] at H
  simp only [map_smul,he] at H
  exact H

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
