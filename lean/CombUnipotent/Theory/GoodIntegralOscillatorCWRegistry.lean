import CombUnipotent.Theory.GoodIntegralOscillatorCWFiniteFamilies

/-! # One registry for any specified set of doubled groups -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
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
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

variable (S : Set ClassicalGroup)

def support : LocalData where
  howePairs := {Q | ∃ R ∈ S, Q ∈ pairs R}
  characters := fun G _ ↦ {X | TestSpaces S G X}

theorem support_pairs (h : R ∈ S) : pairs R ⊆ (support S).howePairs :=
  fun _ hp ↦ ⟨R,h,hp⟩

theorem support_characters (h : R ∈ S) :
    characters R ∈ (support S).characters R.G := TestSpaces.actual R h

theorem support_iff :
    LocalAssumptions (support S) ↔
      ∀ R ∈ S, (∀ Q ∈ pairs R, Q.Closed ∧ Q.Howe) ∧ (characters R).Independent := by
  constructor
  · intro a R h
    exact ⟨fun Q hp ↦ ⟨a.howeClosure Q (support_pairs S h hp),
      a.howeBilinear Q (support_pairs S h hp)⟩,a.characterIndependent _ (support_characters S h)⟩
  intro h
  have a : LocalAssumptions {} := by constructor <;> simp
  refine {a with
    howeBilinear := ?_
    howeClosure := ?_
    characterIndependent := ?_
    characterAdditive := ?_}
  · rintro Q ⟨R,hR,hQ⟩
    exact ((h R hR).1 Q hQ).2
  · rintro Q ⟨R,hR,hQ⟩
    exact ((h R hR).1 Q hQ).1
  · intro G _ X hX
    cases hX with
    | actual R hR => exact (h R hR).2
  intro G _ X hX
  cases hX with
  | actual R _ => exact automatic_additive R

variable {D : LocalData} [a : LocalAssumptions D]

theorem support_of_families (p : ∀ R ∈ S, pairs R ⊆ D.howePairs)
    (h : ∀ R ∈ S, finiteFamilies D R) : LocalAssumptions (support S) := by
  apply (support_iff S).mpr
  intro R hR
  have hc (Q) (hq : Q ∈ pairs R) := a.howeClosure Q (p R hR hq)
  exact ⟨fun Q hq ↦ ⟨hc Q hq,a.howeBilinear Q (p R hR hq)⟩,
    independent_of_families (rank_of_closure hc) (h R hR)⟩

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
