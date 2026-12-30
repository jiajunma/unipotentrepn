import CombUnipotent.Theory.JAMSDualDescent
import Mathlib.LinearAlgebra.BilinearMap

/-! # The positive block weights and their recursively normalized forms -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Analysis

/-- The weight of the first block in the second variable after k steps. -/
def ladderWeight (p q k : ℕ) : ℝ := ((max p q : ℕ) : ℝ) / 2 + (k : ℝ)

/-- The negative of the opposite product polynomial at the given weight. -/
def ladderFactor (p q k : ℕ) : ℝ :=
  (ladderWeight p q k - (p : ℝ) / 2) * (ladderWeight p q k - (q : ℝ) / 2)

variable {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Sum the pullbacks by the entries from the first block to the second. -/
def lowerForm (F : Fin p → Fin q → Module.End ℂ V) (B : Positive.Form V) :
    Positive.Form V :=
  ∑ i, ∑ j, (B.comp (F i j)).compl₂ (F i j)

/-- Start with the given form. At each successor use the new weight in the divisor. -/
def ladderForm (F : Fin p → Fin q → Module.End ℂ V) (B : Positive.Form V) :
    ℕ → Positive.Form V
  | 0 => B
  | k + 1 => ((ladderFactor p q (k + 1) : ℂ)⁻¹) • lowerForm F (ladderForm F B k)

/-- The properties to be proved at a single weight. There is no cross adjoint in this test. -/
def LadderLevel [TopologicalSpace V] (E : Fin n → Fin n → Module.End ℂ V)
    (a : Fin p → Fin n) (b : Fin q → Fin n) (k : ℕ) (B : Positive.Form V) : Prop :=
  Continuous (fun z : V × V ↦ B z.1 z.2) ∧
  (∀ x, Positive.Nonnegative (B x x)) ∧
  (∀ x y, B x (blockSum E a y) = (ladderWeight p q k : ℂ) * B x y) ∧
  BlockAdjoints E a B ∧ BlockAdjoints E b B

end BMSZ.Theory.Paper.JAMS.Minimal
