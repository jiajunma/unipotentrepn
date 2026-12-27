import CombUnipotent.Analysis.IntegralCycleFamilyBar
import CombUnipotent.Analysis.PositiveCompletion

/-! # The canonical Hilbert pair at a preceding row -/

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

open BMSZ.Analysis.Positive
open scoped InnerProductSpace

variable {A : Stage} {X : Smooth A} (b : Witness X)

/-- Use the completion of the invariant form on this very row. The domain
continues to carry its smooth topology. -/
def inclusion : X.E →L[ℂ] b.form.space.H :=
  ⟨b.form.space.embed,UnitaryForm.Space.continuous b.form b.form.space⟩

def conjugate : Bar X.E →L⋆[ℂ] b.form.space.H := (inclusion b).comp ofBar

theorem hilbert (x : X.E) (y : Bar X.E) :
    pair b x y = ⟪conjugate b y,inclusion b x⟫_ℂ :=
  (b.form.space.pair (ofBar y) x).symm

theorem isometry (g : A.G) (x : X.E) :
    ‖inclusion b (X.π g x)‖ = ‖inclusion b x‖ :=
  (b.form.bridge X.strong).norm g x

theorem injective : Function.Injective (inclusion b) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (paired b).left
  intro z
  rw [hilbert,map_sub,h,sub_self,inner_zero_right]

theorem conjugate_injective : Function.Injective (conjugate b) :=
  fun _ _ h ↦ injective b h

theorem dense : DenseRange (inclusion b) := b.form.space.dense

theorem conjugate_dense : DenseRange (conjugate b) :=
  (dense b).comp (show DenseRange (ofBar (E := X.E)) from
    (show Function.Surjective (ofBar (E := X.E)) from fun x ↦ ⟨toBar x,rfl⟩).denseRange)
      (inclusion b).continuous

end Bar

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
