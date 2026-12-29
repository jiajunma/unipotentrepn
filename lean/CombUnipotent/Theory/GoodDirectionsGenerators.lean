import CombUnipotent.Theory.GoodDifferentialApplication
import CombUnipotent.Theory.GoodDirectionsLift

/-! # Canonical full real Lie generators of the complex enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.GoodDirections
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open Analysis.OpenCell.Compact
open GoodDifferential
open Analysis.Polar.Lie NormedSpace
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]

/-- Test the list of enveloping generators only by matrix derivatives at zero. -/
def Full (S : ClassicalGroup) (D : Directions S.G R) : Prop :=
  ∀ X : real S.space, ∃ r : D.generators,
    HasDerivAt (S.native.represent ∘ D.curve r) (matrices S.space X.val) 0

/-- The map of the real Lie algebra into its complex enveloping
algebra. We only need the injectivity and generation properties. -/
structure Generators (S : ClassicalGroup) (R : Type) [Ring R] [Algebra ℂ R] where
  i : real S.space ↪ R
  span : Algebra.adjoin ℂ (Set.range i) = ⊤

namespace Generators

variable (a : S.CoverData) (u : Generators S R)

def dirs : Directions S.G R where
  generators := Set.range u.i
  curve r := axis a r.prop.choose
  span := u.span

theorem curve (X : real S.space) :
    (dirs a u).curve ⟨u.i X,X,rfl⟩ = axis a X := by
  let r : Set.range u.i := ⟨u.i X,X,rfl⟩
  exact congrArg (axis a) (u.i.injective (show u.i r.prop.choose = u.i X from r.prop.choose_spec))

theorem add (r : (dirs a u).generators) (t v : ℝ) :
    (dirs a u).curve r (t+v) = (dirs a u).curve r t * (dirs a u).curve r v :=
  (direction a _).add t v

theorem neg (r : (dirs a u).generators) (t : ℝ) :
    (dirs a u).curve r (-t) = ((dirs a u).curve r t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← add,neg_add_cancel]
  exact (direction a _).zero

theorem full : Full S (dirs a u) := by
  intro X
  refine ⟨⟨u.i X,X,rfl⟩,?_⟩
  rw [curve]
  exact velocity a X

end Generators

end BMSZ.Theory.GoodDirections
