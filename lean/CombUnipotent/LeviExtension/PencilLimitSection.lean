import CombUnipotent.LeviExtension.PencilLimitFixed
import CombUnipotent.LeviExtension.PencilResidualRealization
import CombUnipotent.LeviExtension.CartanPositiveLength

/-! # Push the fixed-pencil conclusion through near_zero -/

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

/-- Push the fixed-pencil conclusion through near_zero. -/
theorem pencil_limit_section (hf : ∀ z : ℂ, z ≠ 0 → ∃ g : G, T + z • L + z ^ 2 • Z = total hE s g z y) : near_zero (LinearEquiv.funUnique Unit ℂ ℂ).symm (fun z ↦ z ≠ 0 → ∃ (k : G) (h : H), T + z • L + z ^ 2 • Z = (s.rep k).conj (z • grading hE + (s.rep h.val).conj (middleLift hE y))) := by
  apply near_zero.all
  intro z hz
  obtain ⟨g, hg⟩ := hf z hz
  exact pencil_limit_fixed hE s H y g z hg

end BMSZ.Theory.LeviExtension.Effective
