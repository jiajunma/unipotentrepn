import CombUnipotent.LeviExtension.LiftAxes
import CombUnipotent.LeviExtension.AxisCriterion

/-! # Clearing an exact block quotient -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.Columns
open BMSZ.Theory.LeviExtension.Punctured
variable {Y : Type} [AddCommGroup Y] [Module Plane Y]
    {ι : Type} [Fintype ι] {P : Submodule Plane Y}
    {π : Y →ₗ[Plane] (ι → Plane)} (b : (ι → Plane) →ₗ[Plane] Y)

/-- On the inducing axis the lift of a quotient is integral after multiplying by a power of the surviving parameter. -/
theorem block_kernel (h : CompactLift.Both π P) (hb : ∀ y ∈ P, b (π y) ∈ P)
    {x : Y} (hx : x ∈ P) {z : ι → Plane} (hz : Columns.s • z = π x) :
  ∃ n : ℕ, Columns.t ^ n • b z ∈ P := by
  have c : Covers Columns.t Columns.s (P.map π) := covers_iff.mpr h.2.2
  obtain ⟨n, hn⟩ := c.cancel (x := z) ⟨x, hx, hz.symm⟩
  obtain ⟨y, hy, he⟩ := hn
  refine ⟨n, ?_⟩
  have hy' := hb y hy
  rw [he, map_smul] at hy'
  exact hy'

end BMSZ.Theory.LeviExtension.CompactLift
