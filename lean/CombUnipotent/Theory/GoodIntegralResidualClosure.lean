import CombUnipotent.Theory.GoodIntegralResidualClosed
import CombUnipotent.Analysis.StarCompactCoker

/-! # The equivariant inclusion of the closed incoming image -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

open StarExact ClassicalGroup
variable {U : ClassicalGroup} {Y : Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : U.G → X →L[ℂ] X} (j : X →L[ℂ] Y.X)
    (hj : ∀ g x, j (t g x) = Y.τ g (j x))

abbrev inclusion := j.range.topologicalClosure.subtypeL

theorem inclusion_range : Set.range (inclusion j) = closure (Set.range j) := by
  ext y
  exact ⟨fun ⟨x,hx⟩ ↦ hx ▸ x.prop,fun h ↦ ⟨⟨y,h⟩,rfl⟩⟩

include hj in
theorem stable (g : U.G) (y) (hy : y ∈ j.range.topologicalClosure) :
    Y.τ g y ∈ j.range.topologicalClosure := by
  have he : Set.MapsTo (Y.τ g) (Set.range j) (Set.range j) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hj g x⟩
  exact he.closure (Y.τ g).continuous hy

theorem tracks (g : U.G) (x) :
    (inclusion j) (restricted Y.τ j.range.topologicalClosure (stable j hj) g x) =
      Y.τ g ((inclusion j) x) := rfl

abbrev outgoing := Weak.cok (tracks j hj)

theorem inclusion_closed : IsClosed (Set.range (inclusion j)) := by
  rw [inclusion_range]
  exact isClosed_closure

theorem exact_at (y : Y.X) :
    (inclusion j).range.mkQL y = 0 ↔ y ∈ closure (Set.range j) := by
  rw [← inclusion_range j]
  exact Submodule.Quotient.mk_eq_zero _

end BMSZ.Theory.GoodIntegral.Residual
