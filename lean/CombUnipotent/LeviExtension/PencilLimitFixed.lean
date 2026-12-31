import CombUnipotent.LeviExtension.PencilResidualRealization
import CombUnipotent.LeviExtension.CartanPositiveLength

/-! # Choose k = g and the identity element of H -/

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

/-- Choose k = g and the identity element of H. -/
theorem pencil_limit_fixed (g : G) (z : ℂ)
    (h : T + z • L + z ^ 2 • Z = total hE s g z y) :
    ∃ (k : G) (h : H), T + z • L + z ^ 2 • Z =
      (s.rep k).conj (z • grading hE + (s.rep h.val).conj (middleLift hE y)) := by
  refine ⟨g, 1, ?_⟩
  have hrep : s.rep ((1 : H)).val = 1 := by
    change s.rep (1 : G) = 1
    exact map_one s.rep
  have hconj : (s.rep ((1 : H)).val).conj (middleLift hE y) =
      middleLift hE y := by
    rw [hrep]
    ext v
    rfl
  rw [hconj]
  exact h

end BMSZ.Theory.LeviExtension.Effective
