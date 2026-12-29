import CombUnipotent.Howe.CoordinateDerivative
import CombUnipotent.Howe.MatrixJacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Derivatives at a variable point of the ordered chart

Use right translation to bring an arbitrary curve back to the origin.
The same calculation gives covariance under conjugation and the line
derivative required for integration by parts after scaling.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact ContinuousLinearMap Filter Topology NormedSpace

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {n : ℕ} {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}

namespace Coordinates

variable (c : Coordinates G B n)

omit [FiniteDimensional ℝ B] in
theorem continuous_word : Continuous c.word :=
  MatrixBox.cont c.d (fun j ↦ c.dir (axis j))

theorem translate (hs : ∀ x, Continuous fun g ↦ π g x)
    (h : ∀ j, Generates π (c.d j) (D j)) (x : E) (L : E →L[ℂ] ℂ)
    {γ : ℝ → G} {Y : B} (hγ : ContinuousAt γ 0) (hy : HasDerivAt (c.T ∘ γ) Y 0) :
    HasDerivAt (fun t ↦ L (π (γ t) x))
      (L (derived D (c.P (Y * c.T (γ 0)⁻¹)) (π (γ 0) x))) 0 := by
  let u (t : ℝ) := γ t * (γ 0)⁻¹
  have hu : HasDerivAt (c.T ∘ u) (Y * c.T (γ 0)⁻¹) 0 := by
    simpa only [Function.comp_def, u, map_mul] using hy.mul_const (c.T (γ 0)⁻¹)
  have he (t) : π (u t) (π (γ 0) x) = π (γ t) x := by
    rw [← mul_apply_eq_comp, ← map_mul, show u t = γ t * (γ 0)⁻¹ from rfl, inv_mul_cancel_right]
  simpa only [he] using coordinate_derivative c (γ := u) hs h (π (γ 0) x) L
    (hγ.mul continuousAt_const) (mul_inv_cancel _) hu

theorem chart_line (hs : ∀ x, Continuous fun g ↦ π g x)
    (h : ∀ j, Generates π (c.d j) (D j)) (x : E) (L : E →L[ℂ] ℂ)
    (r : ℝ) (z v : Box n) :
    HasLineDerivAt ℝ (fun y ↦ L (π (c.word (r • y)) x))
      (L (derived D (c.jac (r • z) (r • v)) (π (c.word (r • z)) x))) z v := by
  let γ (t : ℝ) := c.word (r • (z + t • v))
  have hc : Continuous γ := c.continuous_word.comp (show Continuous
    (fun t : ℝ ↦ r • (z + t • v)) by fun_prop)
  have hy : HasDerivAt (c.T ∘ γ) (fderiv ℝ (c.T ∘ c.word) (r • z) (r • v)) 0 := by
    have hh := (c.smooth.differentiable (by simp) (r • z)).hasFDerivAt.hasLineDerivAt (r • v)
    simpa only [HasLineDerivAt, Function.comp_def, γ, smul_add, show ∀ t : ℝ, r • t • v = t • r • v from fun t ↦ smul_comm r t v] using hh
  have h0 : γ 0 = c.word (r • z) := by simp [γ]
  have hh := c.translate hs h x L hc.continuousAt hy
  rw [h0] at hh
  exact hh

def adjoint (g : G) : Box n →L[ℝ] Box n :=
  c.P.comp (((ContinuousLinearMap.mul ℝ B).flip (c.T g⁻¹)).comp
    (((ContinuousLinearMap.mul ℝ B) (c.T g)).comp c.L))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ B] in
theorem adjoint_spec (g : G) (v : Box n) :
    c.L (c.adjoint g v) = c.T g * c.L v * c.T g⁻¹ := by
  change c.L (c.P (c.T g * c.L v * c.T g⁻¹)) = _
  obtain ⟨y, he⟩ := c.stable g v
  rw [← he, c.left]

theorem covariance [SeparatingDual ℂ E] (hs : ∀ x, Continuous fun g ↦ π g x)
    (h : ∀ j, Generates π (c.d j) (D j)) (g : G) (v : Box n) (x : E) :
    π g (derived D v x) = derived D (c.adjoint g v) (π g x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have := FiniteDimensional.completeSpace ℝ B
  have hy : HasDerivAt (c.T ∘ c.line v) (c.L v) 0 := by
    simp only [Function.comp_def, c.spec]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasStrictDerivAt_exp_smul_const (c.L v) (0:ℝ)).hasDerivAt
  have hd := coordinate_derivative c hs h x (L.comp (π g))
    (c.dir v).cont.continuousAt (c.dir v).zero hy
  rw [c.left] at hd
  let γ (t : ℝ) := g * c.line v t * g⁻¹
  have hγ : Continuous γ :=
    (continuous_const.mul (c.dir v).cont).mul continuous_const
  have hy' : HasDerivAt (c.T ∘ γ) (c.T g * c.L v * c.T g⁻¹) 0 := by
    simpa only [Function.comp_def, γ, map_mul] using
      (hy.const_mul (c.T g)).mul_const (c.T g⁻¹)
  have he (t) : π (γ t) (π g x) = π g (π (c.line v t) x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    simp [γ, mul_assoc]
  have hd' := coordinate_derivative c hs h (π g x) L hγ.continuousAt
    (by simp [γ, (c.dir v).zero]) hy'
  simp only [he] at hd'
  exact hd.unique hd'

end Coordinates
end BMSZ.Howe.Scale
