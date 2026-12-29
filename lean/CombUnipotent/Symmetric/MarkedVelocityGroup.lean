import CombUnipotent.Symmetric.MarkedVelocityEquations
import CombUnipotent.Symmetric.MarkedVelocityMaximum

/-! # Projected real tangents in the ordinary matrix groups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V)

theorem matrix_continuousMul :
    letI := Frame.matrixTopology B
    ContinuousMul (V ≃ₗ[ℂ] V) :=
  matrix_continuousMul_of_formula B (matrix_coordinates_mul B)

include B in
theorem tangent_intersection {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G}
    {R : LieSubalgebra ℝ (End ℂ V)} (hr : IsForm R)
    (hR : ∀ Z, Velocity ρ φ K Z → Z ∈ R) (X : End ℂ V) :
    Velocity ρ φ K X ↔ X ∈ R ∧ X ∈ complexTangent ρ φ K :=
  ⟨fun h ↦ ⟨hR X h, Submodule.subset_span h⟩, fun h ↦ (real_velocity_iff B hr hR h.1).mp h.2⟩

theorem subgroup_coordinates (G : Subgroup (V ≃ₗ[ℂ] V)) :
    letI := Frame.matrixTopology B
    Continuous (fun g : G ↦ Frame.coordinates B (G.subtype g)) := by
  let := Frame.matrixTopology B
  exact (Frame.coordinates_continuous B).comp continuous_subtypeVal

variable {q : Bool}

theorem linear_tangent_intersection (Y : LinearData q V) (K : Subgroup Y.group) (X : End ℂ V) :
    letI := Frame.matrixTopology B
    Velocity Y.group.subtype 1 K X ↔ X ∈ linearLie Y ∧ X ∈ complexTangent Y.group.subtype 1 K := by
  let := Frame.matrixTopology B
  have : ContinuousMul (V ≃ₗ[ℂ] V) := matrix_continuousMul B
  have : ContinuousMul Y.group := Y.group.toSubmonoid.continuousMul
  exact tangent_intersection B (ρ := Y.group.subtype) (linear_isForm Y)
    (fun _ h ↦ Velocity.linear B Y (fun g ↦ g.property) h) X

theorem linear_no_expansion (Y : LinearData q V) (K : Subgroup Y.group)
    (hk : letI := Frame.matrixTopology B
          IsCompact (K : Set Y.group))
    {X : End ℂ V} (hx : X ∈ linearLie Y)
    (ht : letI := Frame.matrixTopology B
          X ∈ complexTangent Y.group.subtype 1 K)
    {v : V} {r : ℝ} (hr : r ≠ 0) (he : X v = (r : ℂ) • v) : v = 0 := by
  let := Frame.matrixTopology B
  exact compact_real_eigenvalue B (subgroup_coordinates B Y.group) hk
    ((linear_tangent_intersection B Y K X).mpr ⟨hx, ht⟩) hr he

variable [FiniteDimensional ℂ V]

theorem unitary_tangent_intersection (Y : UnitaryData V) (K : Subgroup Y.group) (X : End ℂ V) :
    letI := Frame.matrixTopology B
    Velocity Y.group.subtype 1 K X ↔ X ∈ unitaryLie Y ∧ X ∈ complexTangent Y.group.subtype 1 K := by
  let := Frame.matrixTopology B
  have : ContinuousMul (V ≃ₗ[ℂ] V) := matrix_continuousMul B
  have : ContinuousMul Y.group := Y.group.toSubmonoid.continuousMul
  exact tangent_intersection B (ρ := Y.group.subtype) (unitary_isForm Y)
    (fun _ h ↦ Velocity.unitary B Y (fun g ↦ g.property) h) X

theorem unitary_no_expansion (Y : UnitaryData V) (K : Subgroup Y.group)
    (hk : letI := Frame.matrixTopology B
          IsCompact (K : Set Y.group))
    {X : End ℂ V} (hx : X ∈ unitaryLie Y)
    (ht : letI := Frame.matrixTopology B
          X ∈ complexTangent Y.group.subtype 1 K)
    {v : V} {r : ℝ} (hr : r ≠ 0) (he : X v = (r : ℂ) • v) : v = 0 := by
  let := Frame.matrixTopology B
  exact compact_real_eigenvalue B (subgroup_coordinates B Y.group) hk
    ((unitary_tangent_intersection B Y K X).mpr ⟨hx, ht⟩) hr he

end BMSZ.Counting.Symmetric.Marked.Cartan
