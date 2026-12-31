import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Lift equality follows from the grading kernel and middle restriction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (Y : End ℂ V)

/-- Lift equality follows from the grading kernel and middle restriction. -/
theorem pencil_orbit_lift (y : End ℂ (middle Q E)) (hy : ∀ w : middle Q E, (y w : V) = Y w) (h : Y * grading hE = 0) : middleLift hE y = Y := by
  have hYzero : ∀ v : V, Y (grading hE v) = 0 := by
    intro v
    have hv := congrArg (fun f : End ℂ V => f v) h
    simpa [Module.End.mul_apply] using hv
  have hA : ∀ v : V, v ∈ E → Y v = 0 := by
    intro v hv
    have hG : grading hE v = v := grading_left hE hv
    have hv' := hYzero v
    rw [hG] at hv'
    exact hv'
  have hB : ∀ v : V, v ∈ opposite Q E → Y v = 0 := by
    intro v hv
    have hG : grading hE v = -v := grading_right hE hv
    have hv' := hYzero v
    rw [hG, map_neg] at hv'
    exact neg_eq_zero.mp hv'
  apply LinearMap.ext
  intro v
  obtain ⟨x, hx⟩ := hE.coordinates.surjective v
  have hdecomp : v = x.1.val + (x.2.1.val + x.2.2.val) := by
    rw [← hx]
    exact coordinates_apply hE x
  have hL : middleLift hE y v = (y x.2.1 : V) := by
    rw [hdecomp, map_add, map_add, middle_left hE y x.1.prop,
      middle_apply hE y x.2.1, middle_right hE y x.2.2.prop, zero_add, add_zero]
  have hYm : Y x.2.1.val = (y x.2.1 : V) := by
    exact (hy x.2.1).symm
  have hYv : Y v = (y x.2.1 : V) := by
    rw [hdecomp, map_add, map_add, hA x.1.val x.1.prop,
      hB x.2.2.val x.2.2.prop, hYm, zero_add, add_zero]
  exact hL.trans hYv.symm

end BMSZ.Theory.LeviExtension.Effective
