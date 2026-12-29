import CombUnipotent.AC.TestUpper
import CombUnipotent.AC.DimensionDrop
import CombUnipotent.AC.FullArc

/-! # Orbit dimensions and the boundary estimate from the two Cayley assertions -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}



theorem trivial_rank (Q : ClassicalSpace V) : (Isometry.positive Q).k = Q.g := by
  ext x
  rw [mem_k]
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,LinearMap.ext fun v ↦ (Isometry.positive Q).theta_L x v⟩⟩

theorem trivial_orbit (Q : ClassicalSpace V) (x : Module.End ℂ V) :
    Mode.graded.orbit (Isometry.positive Q) x = Mode.full.orbit Q x := by
  ext y
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,ha.1,he⟩
  rintro ⟨a,ha,he⟩
  exact ⟨a,(Isometry.asStabilizer (Q := Q) ⟨a,ha⟩).prop.1,he⟩

variable [FiniteDimensional ℂ V]

theorem formula (hb : GroupBound Q) (ht : TangentCoordinates Q)
    {x : Module.End ℂ V} (hx : x ∈ Q.g) :
    dim (tracePoint Q '' Mode.graded.orbit Q x) = rankAt Q.k x ∧
      TestBound (Mode.graded.orbit Q x) (rankAt Q.k x) := by
  have h := orbit_test hb ht hx
  exact ⟨le_antisymm h.dim_le (ht _ hx).1,h⟩

theorem orbit_dimensions (hb : GroupBound Q) (ht : TangentCoordinates Q)
    (hb' : GroupBound (Isometry.positive Q)) (ht' : TangentCoordinates (Isometry.positive Q)) :
    OrbitDimension Q := by
  intro x hx
  have h := formula hb ht hx
  have h' := formula hb' ht' (x := x) hx
  rw [trivial_rank,trivial_orbit] at h'
  exact ⟨h.1,h.2,h'⟩

theorem strict_of_charts (hb : GroupBound Q) (ht : TangentCoordinates Q)
    (hb' : GroupBound (Isometry.positive Q)) (ht' : TangentCoordinates (Isometry.positive Q)) :
    StrictBoundary Q :=
  strict_of_dimensions (orbit_dimensions hb ht hb' ht')

end BMSZ.AC.Boundary
