import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeFinite

/-! # From pairwise distinction to full linear independence -/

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

namespace Hecke

/-- A pairwise distinction test on the ordinary finite traces. -/
def Distinct (R : ClassicalGroup) : Prop :=
  ∀ {A B : Theory.Action R.G} (a : Admitted R A) (b : Admitted R B),
    A.Simple → B.Simple → trace a = trace b → Nonempty (Theory.Action.Match A B)

def Nonzero (R : ClassicalGroup) : Prop :=
  ∀ {A : Theory.Action R.G} (a : Admitted R A), A.Simple → trace a ≠ 0

theorem independent (h : Distinct R) (n : Nonzero R) : (characters R).Independent := by
  intro I π a s e
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro S
  let ψ : S → Theory.Action R.G := π ∘ Subtype.val
  let q : ∀ i, Admitted R (ψ i) := fun i ↦ a i
  have d (i j : S) (he : trace (q i) = trace (q j)) : i = j := by
    obtain ⟨u⟩ := h (q i) (q j) (s i) (s j) he
    exact Subtype.ext (e i j (GoodTower.equivalence u) (GoodTower.intertwines u))
  have hl : LinearIndependent ℂ (fun i ↦ trace (q i)) := by
    apply Fintype.linearIndependent_iff.mpr
    exact finite_relation q (fun i ↦ s i) d (fun i ↦ n (q i) (s i))
  have he : (characters R).trace ∘ ψ = fun i ↦ trace (q i) :=
    funext fun i ↦ trace_of (q i)
  change LinearIndependent ℂ ((characters R).trace ∘ ψ)
  rw [he]
  exact hl

theorem distinct_nonzero (h : (characters R).Independent) : Distinct R ∧ Nonzero R := by
  have : Fact (LocalData.CharacterIndependentOn (support {R})) :=
    (support_iff _).mpr (by rintro R' hR; obtain rfl : R' = R := hR; exact h)
  constructor
  · intro A B a b sa sb e
    exact CharacterSpace.simple_match (D := support {R}) (support_characters _ rfl)
      a b sa sb ((trace_of a).trans (e.trans (trace_of b).symm))
  intro A a sa he
  have hL := h Unit (fun _ ↦ A) (fun _ ↦ a) (fun _ ↦ sa)
    (fun _ _ _ _ ↦ Subsingleton.elim ..)
  exact hL.ne_zero () ((trace_of a).trans he)

theorem independent_iff : (characters R).Independent ↔ Distinct R ∧ Nonzero R :=
  ⟨distinct_nonzero,fun h ↦ independent h.1 h.2⟩

end Hecke
end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
