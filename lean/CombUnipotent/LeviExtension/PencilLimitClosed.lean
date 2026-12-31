import CombUnipotent.LeviExtension.PencilResidualRealization
import CombUnipotent.LeviExtension.CartanPositiveLength

/-! # Establish the constant regular-vector and near-zero memberships directly -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T L Z : End ℂ V} {E : Submodule ℂ V}
    (hE : Isotropic Q E) {G : Type} [Group G] (s : Cover G Q)
    (H : Subgroup G) (y : End ℂ (middle Q E))

/-- Establish the constant regular-vector and near-zero memberships directly. -/
theorem pencil_limit_closed (hZ : Z ∈ Q.p) :
    regular_vector (LinearEquiv.funUnique Unit ℂ ℂ).symm (fun _ : ℂ => Z) ∧
      near_zero (LinearEquiv.funUnique Unit ℂ ℂ).symm (fun _ : ℂ => Z ∈ Q.p) := by
  constructor
  · exact regular_vector.const (LinearEquiv.funUnique Unit ℂ ℂ).symm Z
  · apply near_zero.all
    intro z
    exact hZ

end BMSZ.Theory.LeviExtension.Effective
