import CombUnipotent.LeviExtension.ColumnMinor
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases

/-! # The two affine charts of a homogeneous matrix in a graded basis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open Polynomial Matrix

abbrev Plane := MvPolynomial (Fin 2) ℂ

/-- The chart with the second parameter set to 1. -/
def atSymbol : Plane →+* ℂ[X] := MvPolynomial.eval₂Hom C ![X,1]

/-- The chart with the filtration parameter set to 1. -/
def atFibre : Plane →+* ℂ[X] := MvPolynomial.eval₂Hom C ![1,X]

theorem eval_symbol (p : Plane) (u : ℂ) :
    (atSymbol p).eval u = MvPolynomial.eval ![u,1] p := by
  have h : (evalRingHom u).comp atSymbol = MvPolynomial.eval ![u,1] := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [atSymbol]
    · intro i
      fin_cases i <;> simp [atSymbol]
  exact DFunLike.congr_fun h p

theorem eval_fibre (p : Plane) (u : ℂ) :
    (atFibre p).eval u = MvPolynomial.eval ![1,u] p := by
  have h : (evalRingHom u).comp atFibre = MvPolynomial.eval ![1,u] := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [atFibre]
    · intro i
      fin_cases i <;> simp [atFibre]
  exact DFunLike.congr_fun h p

variable {ι κ : Type}

/-- A coefficient of the basis vector of degree r i has residual
degree d j - r i. Multiplication by the monomial handles zero entries
also when the row degree exceeds the column degree. -/
def Graded (r : ι → ℕ) (d : κ → ℕ) (F : Matrix ι κ Plane) : Prop :=
  ∀ i j, (MvPolynomial.X (0 : Fin 2) ^ r i * F i j).IsHomogeneous (d j)

theorem scaled_of_graded [Fintype ι] [DecidableEq ι] {r d : ι → ℕ} {F : Matrix ι ι Plane} (h : Graded r d F) :
    Scaled r d (atSymbol.mapMatrix F) (atFibre.mapMatrix F) := by
  intro u hu i j
  change u ^ r i * (atSymbol (F i j)).eval u = (atFibre (F i j)).eval u⁻¹ * u ^ d j
  have hs : u • ![1,u⁻¹] = ![u,1] := by
    funext k
    fin_cases k <;> simp [hu]
  have he := (h i j).eval_smul u ![1,u⁻¹]
  rw [hs] at he
  rw [eval_symbol,eval_fibre,mul_comm _ (u ^ d j)]
  simpa using he

end BMSZ.Theory.LeviExtension.Columns
