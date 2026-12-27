import CombUnipotent.Analysis.IntegralCycleFamilyDualHilbert
import CombUnipotent.Analysis.IntegralCycleFamilyDualDirections

/-! # Compact Sobolev topology on one unitary globalization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Bar
open OpenCell.Closure OpenCell.Compact

variable {A : Stage} {X : Smooth A} (b : Witness X)

/-- The Harish-Chandra topology statement on the preceding unitary row.
The seminorms use all words of compact derivatives, including the empty
word. The Hilbert norm comes from the same witness as the pairing. -/
def Sobolev : Prop :=
  letI : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  WithSeminorms (fun T : {T // Word (X.π ∘ A.native.K.subtype) {d | Direction d} T} ↦
    (normA (inclusion b)).comp T.val.toLinearMap)

theorem source (h : Sobolev b) :
    letI : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
    SmoothTopology (X.π ∘ A.native.K.subtype) {d | Direction d} (normA (inclusion b)) := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  exact smoothTopology_of_generators
    (T := fun T : {T // Word (X.π ∘ A.native.K.subtype) {d | Direction d} T} ↦ T.val)
    (fun T ↦ T.property) h

theorem opposite (h : Sobolev b) :
    letI : UniformSpace (Bar X.E) := IsTopologicalAddGroup.rightUniformSpace _
    SmoothTopology (action X ∘ A.native.K.subtype) {d | Direction d}
      (normD (conjugate b)) := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  exact smooth (E := X.E) (j := inclusion b) (S := X.π ∘ A.native.K.subtype) (source b h)

theorem opposite_weak (h : Exponentials A) :
    letI : UniformSpace (Bar X.E) := IsTopologicalAddGroup.rightUniformSpace _
    WeakOn (action X) {d | Direction d} := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  exact weak (E := X.E) (S := X.π) (weak_on X h)

end Bar

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
