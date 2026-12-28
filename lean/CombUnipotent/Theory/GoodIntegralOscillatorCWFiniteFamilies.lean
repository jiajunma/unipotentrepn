import CombUnipotent.Theory.GoodIntegralOscillatorCWDetection

/-! # Local irreducible character comparisons on the ambient group -/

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

variable {D : LocalData} [LocalAssumptions D]

/-- Only the finitely many simple modules occurring in a putative
linear relation must be covered by a common ordinary test space. -/
def finiteFamilies (D : LocalData) (R : ClassicalGroup) : Prop :=
  ∀ S : Set (Theory.Action R.G), S.Finite → (∀ A ∈ S, Object R A ∧ A.Simple) →
    ∃ X : ClassicalTests R.G, X.space ∈ D.characters R.G ∧
      ∀ A ∈ S, A ∈ X.cw ∧ model X.trace A ∈ D.regularModels

theorem independent_of_families (m : LiftMultiplicity R) (h : finiteFamilies D R) :
    (characters R).Independent := by
  intro I π a s e
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro S
  let ψ : S → Theory.Action R.G := π ∘ Subtype.val
  obtain ⟨X,hX,q⟩ := h (Set.range ψ) (Set.finite_range ψ)
    (by rintro _ ⟨i,rfl⟩; exact ⟨a i,s i⟩)
  apply independent_on ψ (fun i ↦ a i) (fun i ↦ s i)
    (fun i j u he ↦ Subtype.ext (e i j u he)) m X
  · exact fun i ↦ ⟨(q _ (Set.mem_range_self i)).1,
      LocalAssumptions.regularTrace _ (q _ (Set.mem_range_self i)).2⟩
  exact LocalAssumptions.characterIndependent _ hX

theorem families (P : SiegelProblem) (p : pairs P.R ⊆ D.howePairs)
    (h : finiteFamilies D P.R) (l : SiegelLength.Bounds P) : P.Rallis :=
  from_independence P p (independent_of_families
    (rank_of_closure fun Q hQ ↦ LocalAssumptions.howeClosure Q (p hQ)) h) l

theorem families_star (P : SiegelProblem) (p : pairs P.R ⊆ D.howePairs)
    (h : finiteFamilies D P.R) (hP : P.s = .Cstar) : SiegelFrobenius.ClosedSum P.factors :=
  star_independent P p (independent_of_families
    (rank_of_closure fun Q hQ ↦ LocalAssumptions.howeClosure Q (p hQ)) h) hP

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
