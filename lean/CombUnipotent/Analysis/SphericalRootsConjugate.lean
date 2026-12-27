import CombUnipotent.Analysis.SphericalRootsTangent

/-! # Adjoint stability of the Cartan tangent frame from the compact and radial arcs -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent
open scoped Matrix

variable {R : Signature} {m : ℕ}
  {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B}

structure Directions (T : Frame R m K B) (a : Coord R.rank → H) where
  arc : T.Arc (right R m)
  radial : T.Radial a
  scales : T.Scales a
  zero : a 0 = 1
  neg : ∀ t, a (-t) = (a t)⁻¹

namespace Directions
variable {a : Coord R.rank → H} (D : Directions T a)

theorem tangent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : H) (p : X → H)
    (h₀ : p 0 = 1) (hp : DifferentiableAt ℝ (T.ρ ∘ p) 0)
    (hi : DifferentiableAt ℝ (fun x ↦ T.ρ (p x)⁻¹) 0) (x : X) :
    T.ρ g⁻¹ * fderiv ℝ (T.ρ ∘ p) 0 x * T.ρ g ∈ T.Φ.range := by
  let q := fun z ↦ g⁻¹ * p z * g
  have hq : q 0 = 1 := by simp [q,h₀]
  have hu : DifferentiableAt ℝ (T.ρ ∘ q) 0 := by
    simpa only [Function.comp_def,map_mul,q] using
      (hp.const_mul (T.ρ g⁻¹)).mul_const (T.ρ g)
  have hv : DifferentiableAt ℝ (fun z ↦ T.ρ (q z)⁻¹) 0 := by
    simpa only [q,mul_inv_rev,inv_inv,map_mul,mul_assoc] using
      (hi.const_mul (T.ρ g⁻¹)).mul_const (T.ρ g)
  have h := tangent_mem T.Φ.range hu hv (by simp [hq]) (by simp [hq])
    (fun z ↦ by rw [Function.comp_apply,← map_mul,mul_inv_cancel,map_one])
    (fun z ↦ T.span (q z)) x
  have he : T.ρ ∘ q = fun z ↦ T.ρ g⁻¹ * (T.ρ ∘ p) z * T.ρ g := by
    simp only [q,Function.comp_def,map_mul]
  rw [he,fderiv_mul_const' (hp.const_mul _),fderiv_const_mul hp] at h
  exact h

include D in
theorem compact_mem (g : H) (v : Angular R m) :
    T.ρ g⁻¹ * T.Φ (right R m v) * T.ρ g ∈ T.Φ.range := by
  have h := tangent (T := T) g (fun x ↦ (D.arc.f x : H))
    (by simp [D.arc.zero]) (D.arc.smooth.differentiable one_ne_zero 0) (D.arc.inv 0) v
  rw [← D.arc.deriv]
  exact h

include D in
theorem radial_mem (g : H) (v : Coord R.rank) :
    T.ρ g⁻¹ * T.Φ (Polar.Tangent.axis R m v) * T.ρ g ∈ T.Φ.range := by
  have hi : DifferentiableAt ℝ (fun x ↦ T.ρ (a x)⁻¹) 0 := by
    simpa only [Function.comp_def,D.neg] using
      ((D.radial.smooth.differentiable one_ne_zero).comp
        (show Differentiable ℝ (fun x : Coord R.rank ↦ -x) from differentiable_id.neg)) (0 : Coord R.rank)
  have h := tangent (T := T) g a D.zero (D.radial.smooth.differentiable one_ne_zero 0) hi v
  rwa [D.radial.deriv,D.zero,map_one,one_mul] at h

include D in
theorem expanded (g : H) (v : Angular R m) :
    T.ρ g⁻¹ * T.Φ (action R m (height R) (right R m v)) * T.ρ g ∈ T.Φ.range := by
  have h := D.compact_mem (a (height R)*g) v
  rw [mul_inv_rev,map_mul,map_mul,mul_assoc,mul_assoc,
    ← mul_assoc (T.Φ _),D.scales] at h
  rw [mul_assoc (T.ρ (a (height R))),← mul_assoc (T.ρ (a (height R))⁻¹),← map_mul,inv_mul_cancel,map_one,one_mul] at h
  simpa only [mul_assoc] using h

theorem decompose (v : Space R m) :
    ∃ x y : Angular R m, ∃ t : Coord R.rank,
      v = right R m x + action R m (height R) (right R m y) + Polar.Tangent.axis R m t := by
  let d := R.rootVal (height R)
  let y : Angular R m
    | .inl (.inr i) => (v (.inl (.inl (.inl i))) - v (.inl (.inl (.inr i)))) /
      (exp (d i) - exp (-d i))
    | _ => 0
  let x : Angular R m
    | .inl (.inr i) => v (.inl (.inl (.inl i))) - exp (d i) * y (.inl (.inr i))
    | .inr i => v (.inl (.inr i))
    | _ => 0
  refine ⟨x,y,fun i ↦ v (.inr i),?_⟩
  ext i
  rcases i with (((i|i)|i)|i)
  · simp [x,d,right,action,Polar.Tangent.axis]
  · have hp : 0 < d i := positive_root R i
    have he : exp (d i) - exp (-d i) ≠ 0 := sub_ne_zero.mpr
      (exp_injective.ne (by linarith : d i ≠ -d i))
    simp [x,y,d,right,action,Polar.Tangent.axis]
    unfold d at he
    field_simp
    ring
  · simp [x,y,right,action,Polar.Tangent.axis]
  · simp [x,y,right,action,Polar.Tangent.axis]

include D in
theorem stable (g : H) (v : Space R m) :
    ∃ u, T.Φ u = T.ρ g⁻¹ * T.Φ v * T.ρ g := by
  obtain ⟨x,y,t,rfl⟩ := decompose v
  change _ ∈ T.Φ.range
  rw [map_add,map_add,mul_add,mul_add,add_mul,add_mul]
  exact T.Φ.range.add_mem (T.Φ.range.add_mem (D.compact_mem g x) (D.expanded g y))
    (D.radial_mem g t)

end Directions
end BMSZ.Analysis.Positive.ClassicalRoots
