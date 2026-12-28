import CombUnipotent.Analysis.IntegralTenStage
import CombUnipotent.Analysis.OpenCellCompactExtensionSmooth
import CombUnipotent.Analysis.PositiveCompletion
import CombUnipotent.Analysis.SymplecticGrowthOscillator

/-! # The smooth-vector globalization statement on a fixed real form -/

noncomputable section

namespace BMSZ.Theory
open Analysis.SectionTen.InductionStep Analysis.SectionTen Analysis.Positive
open Analysis.OpenCell.Compact Analysis.Symplectic.RadialGrowth
open scoped Classical

namespace GoodGrowth

variable {S : Stage}

def Moderate (Y : Smooth S) := Uniform (weight S.native.coord) Y.π

/-- A continuous derivative operator on each one-parameter subgroup.
The formula at arbitrary time can be iterated in any order. -/
def Operators (X : Smooth S) : Prop :=
  ∀ d : ℝ → S.G, Direction d → ∃ T : X.E →L[ℂ] X.E,
    ∀ x (L : X.E →L[ℂ] ℂ) (s : ℝ), HasDerivAt (fun t ↦ L (X.π (d t) x))
      (L (X.π (d s) (T x))) s

/-- The category for the compact Sobolev topology theorem. It makes
no reference to any theta lift, integral, orbit or cycle prediction. -/
structure Regular (X : Smooth S) : Prop where
  nonzero : Nontrivial X.E
  simple : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)
  complete : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _)
  smooth : Operators X
  growth : Moderate X
  central : Infinitesimal X.d S.center.incl (S.center.character S.rows)

end GoodGrowth

namespace GoodSobolev

variable {A : Stage} {X : Smooth A}

def unitary (b : Witness X) (d : ℝ → A.native.K) (t : ℝ) (y : b.form.space.H) :=
  (b.form.bridge X.strong).act (d t) y

/-- Every strong compact derivative of a single Hilbert vector,
recorded by words in finitely many compact generators. -/
def Vectors (b : Witness X) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℝ → A.native.K), (∀ i, Direction (d i)) ∧
    ∀ u : List (Fin n) → b.form.space.H,
      (∀ i w, HasDerivAt (fun t ↦ unitary b (d i) t (u w)) (u (i :: w)) 0) →
      ∃ x, b.form.space.embed x = u []

/-- The set-theoretic part of the classical smooth globalization
theorem. In particular no continuity of the inverse is a premise. -/
def Globalization (S : Stage) : Prop :=
  ∀ X : Smooth S, GoodGrowth.Regular X → ∀ b : Witness X, Vectors b

end GoodSobolev
end BMSZ.Theory
