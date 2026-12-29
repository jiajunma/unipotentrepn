import CombUnipotent.Howe.ScaleIntegral
import CombUnipotent.Howe.VariableOrbit

/-!
# Moving one rescaled infinitesimal operator through the integral

The logarithmic derivative and its inverse cancel on the support of
the window. Each differentiated window term gains one scale factor.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact Analysis.OpenCell.Frechet
open MeasureTheory ContinuousLinearMap
open scoped SchwartzMap LineDeriv

variable {n : ℕ}

section Algebra

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

theorem derived_axis (D : Fin n → E →L[ℂ] E) (j : Fin n) : derived D (axis j) = D j := by
  simp [derived, axis, Pi.single_apply, ite_smul]

theorem derived_linear (D : Fin n → E →L[ℂ] E) (x : E) (L : E →L[ℂ] ℂ) :
    ∃ f : Box n →ₗ[ℝ] ℂ, ∀ v, f v = L (derived D v x) := by
  refine ⟨∑ j, (LinearMap.proj j).smulRight (L (D j x)), fun v ↦ ?_⟩
  rw [derived_apply, LinearMap.sum_apply]
  rfl

end Algebra

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}

namespace Window

variable (a : Window c) (hs : ∀ x, Continuous fun g ↦ π g x)
  (h : ∀ j, Generates π (c.d j) (D j))

def integrand (D : Fin n → E →L[ℂ] E) (π : G →* (E →L[ℂ] E))
    (r : ℝ) (φ : 𝓢(Box n, ℂ)) (y : E) (L : E →L[ℂ] ℂ) (j : Fin n) (x : Box n) :=
  a.density r φ x * L (derived D (c.jac (r • x) (r • axis j)) (π (c.word (r • x)) y))

include hs in
omit [FirstCountableTopology E] [CompleteSpace E] in
theorem integrand_int {r : ℝ} (hr : r ≠ 0) (φ : 𝓢(Box n, ℂ)) (y : E)
    (L : E →L[ℂ] ℂ) (j : Fin n) : Integrable (a.integrand D π r φ y L j) := by
  refine Continuous.integrable_of_hasCompactSupport ((a.density_cont r φ).mul ?_)
    (a.density_compact hr φ).mul_right
  simp only [derived_apply]
  refine continuous_finsetSum _ (fun i _ ↦ ?_)
  have h₁ : Continuous (fun x : Box n ↦ c.jac (r • x) (r • axis j) i) :=
    (continuous_apply i).comp ((c.jac_smooth.continuous.comp
      (show Continuous (fun x : Box n ↦ r • x) by fun_prop)).clm_apply (continuous_const (y := r • axis j)))
  have h₂ : Continuous (fun x : Box n ↦ L (D i (π (c.word (r • x)) y))) :=
    L.continuous.comp ((D i).continuous.comp ((hs y).comp
      (c.continuous_word.comp (show Continuous (fun x : Box n ↦ r • x) by fun_prop))))
  exact h₁.smul h₂

include hs h in
theorem parts {r : ℝ} (hr : r ≠ 0) (φ : 𝓢(Box n, ℂ)) (y : E)
    (L : E →L[ℂ] ℂ) (j : Fin n) :
    (∫ x, a.integrand D π r φ y L j x) =
      -(L (a.smear hs r (∂_{axis j} φ) y) +
        (r:ℂ) * L ((a.diff (axis j)).smear hs r φ y)) := by
  let b := a.diff (axis j)
  let ψ := ∂_{axis j} φ
  let g (x : Box n) := L (π (c.word (r • x)) y)
  let f' (x : Box n) := a.density r ψ x + (r:ℂ) * b.density r φ x
  have h₁ := a.applied hs r ψ y L
  have h₂ := b.applied hs r φ y L
  have hi : Integrable (fun x ↦ f' x * g x) := by
    simp only [f', add_mul, mul_assoc]
    exact h₁.1.add (h₂.1.const_mul _)
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (f := a.density r φ)
    (f' := f') (g := g) hi (a.integrand_int (D := D) hs hr φ y L j)
    (a.applied hs r φ y L).1 (fun x _ ↦ a.density_line r φ x (axis j))
    (fun x _ ↦ c.chart_line hs h y L r x (axis j))
  apply he.trans
  change -(∫ x, f' x * g x) = -(L (a.smear hs r ψ y) + (r:ℂ) * L (b.smear hs r φ y))
  simp only [f', g, add_mul, mul_assoc]
  rw [integral_add h₁.1 (h₂.1.const_mul _), integral_const_mul, h₁.2, h₂.2]

omit [IsTopologicalGroup G] [FirstCountableTopology E] [CompleteSpace E] in
theorem cancel_matrix (r : ℝ) (φ : 𝓢(Box n, ℂ)) (y : E) (L : E →L[ℂ] ℂ)
    (v x : Box n) :
    (∑ j, (a.mul v j).integrand D π r φ y L j x) =
      a.density r φ x * ((r:ℂ) * L (derived D v (π (c.word (r • x)) y))) := by
  by_cases hx : a.f (r • x) = 0
  · simp [integrand, density, mul, hx]
  have hj := a.good _ (subset_tsupport _ hx)
  let R := c.lift (r • x)
  let J := c.jac (r • x)
  obtain ⟨f, hf⟩ := derived_linear D (π (c.word (r • x)) y) L
  have he : ∑ j, (R v j) • f (J (r • axis j)) = r • f v := by
    simp_rw [← map_smul]
    rw [← map_sum, ← map_sum]
    simp_rw [smul_comm (R v _) r]
    rw [← Finset.smul_sum, sum_axes, map_smul, map_smul]
    have hh : J (R v) = v := DFunLike.congr_fun hj v
    rw [hh, map_smul]
  have hh := congrArg (a.density r φ x * ·) he
  rw [Finset.mul_sum] at hh
  simp only [Complex.real_smul, hf] at hh
  refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) hh
  simp only [integrand, density, mul, R, J]
  ring

include hs h in
theorem scaled_generator [T2Space E] {r : ℝ} (hr : r ≠ 0) (φ : 𝓢(Box n, ℂ))
    (y : E) (v : Box n) :
    (r:ℂ) • derived D v (a.smear hs r φ y) =
      -∑ j, ((a.mul v j).smear hs r (∂_{axis j} φ) y +
        (r:ℂ) • ((a.mul v j).diff (axis j)).smear hs r φ y) := by
  have : SeparatingDual ℂ E := by
    constructor
    intro z hz
    obtain ⟨p, hp⟩ := (PolynormableSpace.withSeminorms ℂ E).separating_of_T1 z hz
    obtain ⟨L, _, he⟩ := norming p.prop z
    exact ⟨L, fun hL ↦ hp (by rw [← he, hL, norm_zero])⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let F := L.comp ((r:ℂ) • derived D v)
  change F (a.smear hs r φ y) = _
  rw [(a.applied hs r φ y F).2]
  have he (x) : a.density r φ x * F (π (c.word (r • x)) y) =
      ∑ j, (a.mul v j).integrand D π r φ y L j x := by
    rw [a.cancel_matrix]
    simp [F]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ ↦ (a.mul v j).integrand_int hs hr φ y L j),
    map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(a.mul v j).parts hs h hr φ y L j, map_add, map_smul, smul_eq_mul]

end Window
end BMSZ.Howe.Scale
