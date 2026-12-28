import CombUnipotent.Analysis.OpenCellRallisSequence

/-! # Filtrations and the separate bounds for the normalized scalar series -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual

variable {G X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

def Subrepresentation (π : G → X →L[ℂ] X) (M : Submodule ℂ X) : Prop :=
  IsClosed (M : Set X) ∧ ∀ g x, x ∈ M → π g x ∈ M

inductive Chain (π : G → X →L[ℂ] X) (M : Submodule ℂ X) : Submodule ℂ X → ℕ → Prop
  | start : Subrepresentation π M → Chain π M M 0
  | step {N N' n} : Chain π M N n → N < N' → Subrepresentation π N' → Chain π M N' (n+1)

/-- An upper bound, independent of the choice of submodules, on the length
of a strict filtration of the principal series. -/
def AtMost (π : G → X →L[ℂ] X) (l : ℕ) : Prop :=
  ∀ n, Chain π ⊥ ⊤ n → n ≤ l

end BMSZ.Theory.SiegelResidual

namespace BMSZ.Theory.SiegelLength
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup.Family
open scoped Classical

variable {H : Type} [Group H]

/-- The single-series bound, with the two linear symplectic
characters distinguished by triviality. -/
def width (s : Kind) (k : ℕ) (ψ : H →* ℂ) : ℕ :=
  match s with
  | .B => k / 2 + 1
  | .D => k / 2 + if (k / 2 + if ψ = 1 then 0 else 1) % 2 = 0 then 1 else 0
  | .C | .M => 2
  | .Dstar => 1
  | .Cstar => k + 1

def Bounds (P : SiegelProblem) : Prop :=
  ∀ i, SiegelResidual.AtMost (P.factors.series i).τ (width P.s P.xs.sum (P.factors.ψ i))

end BMSZ.Theory.SiegelLength
