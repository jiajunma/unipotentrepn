import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The grading kernel is exactly the middle subspace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (Y : End ℂ V)

/-- The grading kernel is exactly the middle subspace. -/
theorem pencil_orbit_kernel (x : V) : grading hE x = 0 ↔ x ∈ middle Q E := by
  constructor
  · intro hgr
    let b := hE.coordinates.symm x
    have hxb : hE.coordinates b = x := hE.coordinates.apply_symm_apply x
    have hzero : hE.coordinates (b.1, 0, -b.2.2) = 0 := by
      calc
        hE.coordinates (b.1, 0, -b.2.2) = grading hE (hE.coordinates b) :=
          (CompactBase.grading_blocks hE b).symm
        _ = grading hE x := by rw [hxb]
        _ = 0 := hgr
    have hcomp : (b.1, 0, -b.2.2) =
        (0 : E × middle Q E × opposite Q E) := by
      apply hE.coordinates.injective
      rw [map_zero]
      exact hzero
    have hb1 : b.1 = 0 := by
      simpa using congrArg (fun z => z.1) hcomp
    have hneg : -b.2.2 = 0 := by
      simpa using congrArg (fun z => z.2.2) hcomp
    have hb22 : b.2.2 = 0 := neg_eq_zero.mp hneg
    have hxcoord : x = (b.1 : V) + ((b.2.1 : V) + (b.2.2 : V)) := by
      rw [← hxb]
      exact coordinates_apply hE b
    have hxval : x = (b.2.1 : V) := by
      rw [hxcoord, hb1, hb22]
      simp
    rw [hxval]
    exact b.2.1.prop
  · intro hx
    exact grading_middle hE hx

end BMSZ.Theory.LeviExtension.Effective
