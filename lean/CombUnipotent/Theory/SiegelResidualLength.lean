import CombUnipotent.Theory.SiegelResidualRepresent

/-! # A composition-length test on closed invariant subspaces -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

open StarExact.IntegralTests
variable {G X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : G → X →L[ℂ] X}

def Subrepresentation (π : G → X →L[ℂ] X) (M : Submodule ℂ X) : Prop :=
  IsClosed (M : Set X) ∧ ∀ g x, x ∈ M → π g x ∈ M

inductive Chain (π : G → X →L[ℂ] X) (M : Submodule ℂ X) : Submodule ℂ X → ℕ → Prop
  | start : Subrepresentation π M → Chain π M M 0
  | step {N N' n} : Chain π M N n → N < N' → Subrepresentation π N' → Chain π M N' (n+1)

/-- An upper bound, independent of the choice of submodules, on the length
of a strict filtration of the principal series. -/
def AtMost (π : G → X →L[ℂ] X) (l : ℕ) : Prop :=
  ∀ n, Chain π ⊥ ⊤ n → n ≤ l

variable {M N S : Submodule ℂ X} {n m : ℕ}

theorem concatenate (h : Chain π M N n) (h' : Chain π N S m) :
    Chain π M S (n+m) := by
  induction h' with
  | start => exact h
  | step _ h₁ h₂ ih => exact ih.step h₁ h₂

theorem first_sub (h : Chain π M N n) : Subrepresentation π M := by
  induction h with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem saturated (h : Chain π ⊥ M n) (h' : Chain π N ⊤ m)
    (hMN : M ≤ N) (hl : AtMost π (n+m)) : N = M := by
  by_contra he
  have hlt : M < N := lt_of_le_of_ne hMN (Ne.symm he)
  have := hl _ (concatenate (h.step hlt (first_sub h')) h')
  omega

variable {I : Type} [Fintype I]

theorem indexed (V : Finset I → Submodule ℂ X)
    (hc : ∀ J, Subrepresentation π (V J)) (hs : StrictMono V) :
    Chain π (V ∅) (V Finset.univ) (Fintype.card I) := by
  have h (J : Finset I) : Chain π (V ∅) (V J) J.card := by
    induction J using Finset.induction_on with
    | empty => exact .start (hc _)
    | @insert a J ha ih =>
      rw [Finset.card_insert_of_notMem ha]
      exact .step ih (hs (Finset.ssubset_insert ha)) (hc _)
  exact h Finset.univ

end BMSZ.Theory.SiegelResidual
