import CombUnipotent.Analysis.OpenCellCompactOrbitTransverse

/-! # Canonical dual columns for a maximal isotropic radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Hyperbolic
variable {U Z D I : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup U] [Module ℝ U]
  {a : I → U →ₗ[ℝ] U} {b : I → D →ₗ[ℝ] D} {c : I → Z →ₗ[ℝ] Z}
  {e f : U × Z →ₗ[ℝ] D}

/-- Matrix data for a nondegenerate symmetric or alternating real form.
The extra operators are closed under form adjoints and Euclidean adjoints. -/
structure Space (b : I → D →ₗ[ℝ] D) where
  R : D ≃ₗ[ℝ] D
  sign : ℝ
  flip : ∀ x y, ⟪R x,y⟫_ℝ = sign * ⟪R y,x⟫_ℝ
  adj : I → I
  involution : Function.Involutive adj
  compatible : ∀ i x y, ⟪R (b i x),y⟫_ℝ = ⟪R x,b (adj i) y⟫_ℝ
  transpose : ∀ i, ∃ j, ∀ x y, ⟪x,b i y⟫_ℝ = ⟪b j x,y⟫_ℝ

namespace Space
variable (M : Space b) (he : Function.Injective e)

def form (x y : D) := ⟪M.R y,x⟫_ℝ

omit [FiniteDimensional ℝ D] in
theorem swap (x y) : M.form x y = M.sign * M.form y x := M.flip y x

omit [FiniteDimensional ℝ D] in
theorem add_left (x y z) : M.form (x+y) z = M.form x z + M.form y z := inner_add_right _ _ _

omit [FiniteDimensional ℝ D] in
theorem add_right (x y z) : M.form x (y+z) = M.form x y + M.form x z := by
  rw [form,map_add,inner_add_left]; rfl

omit [FiniteDimensional ℝ D] in
theorem zero_left (x) : M.form 0 x = 0 := inner_zero_right _

omit [FiniteDimensional ℝ D] in
theorem zero_right (x) : M.form x 0 = 0 := by rw [form,map_zero,inner_zero_left]

/-- Use the Euclidean adjoint on the image of the given injection. -/
def raw : Z →ₗ[ℝ] D := M.R.symm.toLinearMap.comp (e.range.subtype.comp
  (LinearMap.adjoint ((LinearMap.snd ℝ U Z).comp (LinearEquiv.ofInjective e he).symm.toLinearMap)))

theorem raw_mem (z) : M.R (M.raw he z) ∈ e.range := by
  simp only [raw,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  exact Subtype.prop _

theorem raw_pair (x : U × Z) (z) : M.form (e x) (M.raw he z) = ⟪z,x.2⟫_ℝ := by
  simp only [form,raw,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  let t := LinearEquiv.ofInjective e he
  let p := (LinearMap.snd ℝ U Z).comp t.symm.toLinearMap
  change ⟪LinearMap.adjoint p z,t x⟫_ℝ = _
  rw [LinearMap.adjoint_inner_left]
  simp [p]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem raw_unique {v w : D} (hv : M.R v ∈ e.range) (hw : M.R w ∈ e.range)
    (h : ∀ x, M.form (e x) v = M.form (e x) w) : v = w := by
  let r : e.range := ⟨M.R v,hv⟩
  let s : e.range := ⟨M.R w,hw⟩
  have heq : r = s := by
    apply ext_inner_right ℝ
    rintro ⟨y,⟨x,rfl⟩⟩
    exact h x
  exact M.R.injective (congrArg Subtype.val heq)

end Space
end Hyperbolic
end Compact
end BMSZ.Analysis.OpenCell
