import CombUnipotent.LeviExtension.LiftAxes
import CombUnipotent.LeviExtension.AxisCriterion

/-! # Clearing an arbitrary lifted block -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.Columns
open BMSZ.Theory.LeviExtension.Punctured
variable {Y : Type} [AddCommGroup Y] [Module Plane Y] {ι : Type} [Fintype ι] {P : Submodule Plane Y} {π : Y →ₗ[Plane] (ι → Plane)} (b : (ι → Plane) →ₗ[Plane] Y)

/-- Every vector on the inducing line has a representative in the lattice after multiplication by a parameter power. -/
theorem block_clear (h : CompactLift.Both π P) (hb : ∀ y ∈ P, b (π y) ∈ P)
    (x : ι → Plane) :
  ∃ (n : ℕ) (z : ι → Plane), Columns.t ^ n • b x - Columns.s • b z ∈ P := by
  have c : Covers Columns.t Columns.s (P.map π) := covers_iff.mpr h.2.2
  obtain ⟨n, z, y, hy, he⟩ := c.power x
  refine ⟨n, z, ?_⟩
  have hp := hb y hy
  rw [he, map_sub, map_smul, map_smul] at hp
  exact hp

end BMSZ.Theory.LeviExtension.CompactLift
