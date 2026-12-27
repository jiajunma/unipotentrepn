import CombUnipotent.Analysis.IntegralCycleFamilyParabolicClassical

/-! # Representation level support for scalar parabolic induction -/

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

namespace Weak

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {k : Cases s xs} {F : ClassicalGroup.Family A U R s xs q} (u : F.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)} {d : A.CoverData} {b : U.CoverData}
  {L : Layers A.V X} {M : Layers U.V Y} {ys : DualPart} {v : MarkedCycle}

/-- The matrix associated variety of a representation admitting a good
filtration. It is defined without choosing a particular filtration. -/
def variety (d : A.CoverData) (π : A.G →* (X →L[ℂ] X)) : Set (Module.End ℂ A.V) :=
  {T | ∃ L, Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) L ∧
    T ∈ matrices (A := A) L}

/-- On every good filtration the variety is exactly the set of matrix
points of the graded support. -/
theorem variety_eq [SeparatingDual ℂ X]
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) L) :
    variety d π = matrices (A := A) L := by
  ext T
  refine ⟨?_,fun h ↦ ⟨_,f,h⟩⟩
  rintro ⟨L',g,hg⟩
  change Moment.point T ∈ Module.support (Poly A.V) L.Gr
  rw [support_eq f g]
  exact hg

/-- Representation-level associated variety inclusion for normalized
induction with a character on the general linear block. -/
def induction_inclusion (d : A.CoverData) (b : U.CoverData)
    (π : A.G →* (X →L[ℂ] X)) (ρ : U.G →* (Y →L[ℂ] Y)) : Prop :=
  variety b ρ ⊆ @closure _ (Zariski.topology (Module.End ℂ U.V))
    (saturation (flag u) (middle_equiv u) (variety d π))

theorem induction_inclusion_iff [SeparatingDual ℂ Y]
    (ha : (assignment d ys).has π v)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) L)
    (g : Layers.Good (U.native.paths b.finite) U.native.K.subtype (⇑ρ) M) :
    induction_inclusion u d b π ρ ↔
      parabolic_support (A := A) (U := U) (finrank ℂ u.split.flag) L M := by
  have := ha.2.1.dual
  rw [induction_inclusion,variety_eq (d := d) f,variety_eq (d := b) g]
  exact classical_support_iff u ha f

/-- Only the source needs separation when deducing the support estimate. -/
theorem support_of_induction
    (ha : (assignment d ys).has π v)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) L)
    (g : Layers.Good (U.native.paths b.finite) U.native.K.subtype (⇑ρ) M)
    (h : induction_inclusion u d b π ρ) :
    parabolic_support (A := A) (U := U) (finrank ℂ u.split.flag) L M := by
  have := ha.2.1.dual
  rw [induction_inclusion,variety_eq (d := d) f] at h
  exact (classical_support_iff u ha f).mp (fun _ ht ↦ h ⟨_,g,ht⟩)

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
