import Mathlib.Algebra.Lie.Sl2
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Neutral elements in Counting v4, Definition 2.4 and Remarks 2.5

The adjoint weights below are weights of the Lie algebra itself, independent of
a choice of a faithful matrix realization. The auxiliary subspaces will also be
used for two triples with the same raising element.
-/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A representative of a nilpotent orbit. The zero homomorphism is allowed. -/
def Triple (h e f : L) : Prop :=
  IsSl2Triple h e f ∨ (h = 0 ∧ e = 0 ∧ f = 0)

/-- The union of the weight spaces of the neutral element. -/
def weights (h : L) : Set L := {v | ∃ a : ℂ, ⁅h, v⁆ = a • v}

/-- Ordinary evenness, using all weights of the adjoint representation. -/
def EvenWeights (h : L) : Prop :=
  ∀ a : ℂ, (toEnd ℂ L L h).HasEigenvalue a → ∃ n : ℤ, a = 2 * (n : ℂ)

/-- Highest vectors of weights strictly below the indicated bound, in a given subspace. -/
def pieces (h e : L) (K : Submodule ℂ L) (n : ℕ) : Submodule ℂ L :=
  Submodule.span ℂ {v | v ∈ K ∧ ⁅e, v⁆ = 0 ∧
    ∃ j : ℕ, j < n ∧ ⁅h, v⁆ = (j : ℂ) • v}

/-- The strict positivity condition is needed to contract a difference of neutral elements. -/
def positive (h : L) : Set L :=
  {v | ∃ j : ℕ, 0 < j ∧ ⁅h, v⁆ = (j : ℂ) • v}

end BMSZ.Counting.Analytic
