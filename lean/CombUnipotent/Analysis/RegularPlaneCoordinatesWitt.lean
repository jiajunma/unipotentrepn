import CombUnipotent.Analysis.RegularPlaneCoordinatesCover

/-!
# Orthogonal transformations in null coordinates

The identities are for the quadratic form q(x,y)=x*y. The change
(x,y) ↦ (x+y,x-y) carries X*Y to the usual x²-y². The representation
may be any faithful subgroup containing the positive diagonal boosts.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open Real

abbrev Plane := ℝ × ℝ

def nullCoordinates : Plane ≃ₗ[ℝ] Plane where
  toFun z := (z.1+z.2,z.1-z.2)
  invFun z := ((z.1+z.2)/2,(z.1-z.2)/2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp <;> ring
  map_add' u v := by ext <;> simp <;> ring
  map_smul' r z := by ext <;> simp <;> ring

theorem nullCoordinates_form (z : Plane) :
    (nullCoordinates z).1 * (nullCoordinates z).2 = z.1^2 - z.2^2 := by
  change (z.1+z.2) * (z.1-z.2) = _
  ring

structure Witt (G : Type*) [Group G] [TopologicalSpace G] where
  ρ : G →* Module.End ℝ Plane
  faithful : Function.Injective ρ
  form : ∀ g z, (ρ g z).1 * (ρ g z).2 = z.1 * z.2
  action : ∀ z, Continuous (fun g ↦ ρ g z)
  boost : ℝ → G
  cont : Continuous boost
  diagonal : ∀ r z, ρ (boost r) z = (exp r * z.1,exp (-r) * z.2)

namespace Witt
variable {G : Type*} [Group G] [TopologicalSpace G] (W : Witt G)

def s (g : G) := (W.ρ g (1,1)).1

theorem s_inv (g : G) : (W.ρ g (1,1)).2 = (W.s g)⁻¹ := by
  have he : W.s g * (W.ρ g (1,1)).2 = 1 := by simpa [s] using W.form g (1,1)
  exact eq_inv_of_mul_eq_one_right he

theorem s_ne (g : G) : W.s g ≠ 0 := by
  have he : W.s g * (W.ρ g (1,1)).2 = 1 := by simpa [s] using W.form g (1,1)
  exact left_ne_zero_of_mul_eq_one he

/-- The two alternatives are the two permutations of the isotropic lines. -/
theorem alternatives (g : G) :
    (∀ z, W.ρ g z = (W.s g*z.1,(W.s g)⁻¹*z.2)) ∨
    (∀ z, W.ρ g z = (W.s g*z.2,(W.s g)⁻¹*z.1)) := by
  let u := W.ρ g (1,0)
  let v := W.ρ g (0,1)
  have hu : u.1 * u.2 = 0 := by simpa [u] using W.form g (1,0)
  have hv : v.1 * v.2 = 0 := by simpa [v] using W.form g (0,1)
  have hs : W.ρ g (1,1) = u+v := by
    rw [show ((1,1) : Plane) = (1,0)+(0,1) by simp, map_add]
  have h₁ : W.s g = u.1+v.1 := congrArg Prod.fst hs
  have h₂ : (W.s g)⁻¹ = u.2+v.2 := (W.s_inv g).symm.trans (congrArg Prod.snd hs)
  have ht (z : Plane) : W.ρ g z = z.1 • u + z.2 • v := by
    conv_lhs => rw [show z = z.1 • ((1,0) : Plane) + z.2 • ((0,1) : Plane) by ext <;> simp]
    rw [map_add,map_smul,map_smul]
  rcases mul_eq_zero.mp hu with h|h
  · have hv' : v.2 = 0 := (mul_eq_zero.mp hv).resolve_left (fun h' ↦
      W.s_ne g (by rw [h₁,h,h',add_zero]))
    right
    intro z
    rw [ht,h₂,h₁]
    ext <;> simp [h,hv',mul_comm]
  · have hv' : v.1 = 0 := (mul_eq_zero.mp hv).resolve_right (fun h' ↦
      inv_ne_zero (W.s_ne g) (by rw [h₂,h,h',add_zero]))
    left
    intro z
    rw [ht,h₂,h₁]
    ext <;> simp [h,hv',mul_comm]

def t (g : G) := log |W.s g|

theorem dist (g x : G) : |W.t (g⁻¹*x)| = |W.t x - W.t g| := by
  suffices h : ∀ y, |W.t y| = |W.t (g*y) - W.t g| by simpa using h (g⁻¹*x)
  intro y
  have he : W.s (g*y) = (W.ρ g (W.ρ y (1,1))).1 := by rw [s,map_mul]; rfl
  unfold t
  rw [he]
  rcases W.alternatives g with h|h
  · rw [h]
    change _ = |log |W.s g * W.s y| - _|
    rw [abs_mul,Real.log_mul (abs_ne_zero.mpr (W.s_ne _)) (abs_ne_zero.mpr (W.s_ne _)),
      add_sub_cancel_left]
  · rw [h]
    simp only [W.s_inv]
    rw [abs_mul,Real.log_mul (abs_ne_zero.mpr (W.s_ne _))
      (abs_ne_zero.mpr (inv_ne_zero (W.s_ne _))),add_sub_cancel_left,
      abs_inv,Real.log_inv,abs_neg]

theorem shift (r : ℝ) (x : G) : W.t (W.boost r * x) = r + W.t x := by
  have he : W.s (W.boost r * x) = exp r * W.s x := by
    change (W.ρ (W.boost r * x) (1,1)).1 = _
    rw [map_mul,mul_apply_eq_comp,W.diagonal]
    rfl
  unfold t
  rw [he,abs_mul,abs_of_pos (exp_pos r),Real.log_mul (exp_ne_zero r)
    (abs_ne_zero.mpr (W.s_ne _)),Real.log_exp]

end Witt
end BMSZ.Analysis.Positive.RegularPlane
