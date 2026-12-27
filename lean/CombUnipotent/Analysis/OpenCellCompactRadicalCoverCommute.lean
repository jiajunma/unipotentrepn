import CombUnipotent.Analysis.OpenCellCompactRadicalCoverKernel

/-! # Fourth powers in a double cover of a two-step nilpotent group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace RadicalCover
variable {H A : Type*} [Group H] [Monoid A] {B : H →* A} {N : Subgroup H}
variable (C : Data B N)


include C in
theorem corrected {x y : H} (hx : x ∈ N) (hy : y ∈ N) :
    ∃ z ∈ N, (∀ w ∈ N, Commute z w) ∧ x*(y*y) = z*(y*y)*x := by
  let c := x*y*x⁻¹*y⁻¹
  let z := c*(y*c*y⁻¹)
  have hc : c ∈ N := N.mul_mem (N.mul_mem (N.mul_mem hx hy) (N.inv_mem hx)) (N.inv_mem hy)
  have hz : z ∈ N := N.mul_mem hc (N.mul_mem (N.mul_mem hy hc) (N.inv_mem hy))
  have h₂ (w) (hw : w ∈ N) : Commute (B c) (B w) := C.two _ hx _ hy _ hw
  refine ⟨z,hz,fun w hw ↦ ?_,?_⟩
  · have he : B z = B (c*c) := by
      rw [show z = _ from rfl,map_mul,map_mul B (y*c),map_mul B y,← (h₂ y hy).eq,mul_assoc,
        ← map_mul,mul_inv_cancel,map_one,mul_one,map_mul B c]
    have hm : B (z*(c*c)⁻¹) = 1 := by
      rw [map_mul,he,← map_mul,mul_inv_cancel,map_one]
    have hh := (central C.small hm w).mul_left (central_square C.small (h₂ w hw))
    rwa [inv_mul_cancel_right] at hh
  · simp [z,c,mul_assoc]

theorem mul_four (x y z : H) (hz : Commute z x) (hz' : Commute z y)
    (he : x*(y*y) = z*(y*y)*x) :
    (x*x)*(x*x)*((y*y)*(y*y)) =
      ((x*x)*(y*y)*z)*((x*x)*(y*y)*z) := by
  let u := x*x
  let v := y*y
  have hc : Commute z v := hz'.mul_right hz'
  have hu : Commute z u := hz.mul_right hz
  have ha : u*v = z*z*(v*u) := by
    change x*x*(y*y) = z*z*(y*y*(x*x))
    rw [mul_assoc x x,he,← mul_assoc x,← mul_assoc x,← hz.eq,mul_assoc z x,he]
    simp only [mul_assoc]
  have hb := (hu.mul_right hc).symm
  change u*u*(v*v) = u*v*z*(u*v*z)
  calc
    _ = u * (u*v) * v := by simp only [mul_assoc]
    _ = u * (z*z*(v*u)) * v := by rw [ha]
    _ = u*v*(u*v)*(z*z) := by
      rw [((hc.mul_right hu).mul_left (hc.mul_right hu)).eq,
        ← mul_assoc u (v*u) (z*z),mul_assoc _ (z*z) v, (hc.mul_left hc).eq]
      simp only [mul_assoc]
    _ = _ := by rw [mul_assoc (u*v) z,← mul_assoc z,hb.symm.eq]; simp only [mul_assoc]

end RadicalCover

end Compact
end BMSZ.Analysis.OpenCell
