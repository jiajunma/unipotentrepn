import CombUnipotent.Howe.MatrixJacobian
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Compact windows for rescaled integration by parts

Keep the cutoff in the unscaled group coordinate. Multiplication by a
smooth coefficient of the inverse matrix and differentiation preserve
the support condition. This permits any finite number of derivatives.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology ContinuousLinearMap
open scoped ContDiff SchwartzMap LineDeriv

variable {G B : Type} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {c : Coordinates G B n}

structure Window (c : Coordinates G B n) where
  f : Box n → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  good : ∀ x ∈ tsupport f, c.jac x * c.lift x = 1

namespace Window

theorem exists_one (c : Coordinates G B n) :
    ∃ a : Window c, ∀ᶠ x in 𝓝 0, a.f x = 1 := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp c.jac_lift
  let β : ContDiffBump (0 : Box n) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨⟨fun x ↦ β x, Complex.ofRealCLM.contDiff.comp β.contDiff,
    β.hasCompactSupport.comp_left Complex.ofReal_zero, fun x hx ↦ ?_⟩, ?_⟩
  · have hm := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero β hx
    rw [β.tsupport_eq] at hm
    exact hs hm
  filter_upwards [β.eventuallyEq_one] with x hx
  rw [show β x = 1 from hx, Complex.ofReal_one]

def unit (c : Coordinates G B n) := (exists_one c).choose

theorem unit_near (c : Coordinates G B n) : ∀ᶠ x in 𝓝 0, (unit c).f x = 1 :=
  (exists_one c).choose_spec

theorem unit_zero (c : Coordinates G B n) : (unit c).f 0 = 1 := (unit_near c).self_of_nhds

variable (a : Window c)

def mul (v : Box n) (j : Fin n) : Window c where
  f x := a.f x * ((c.lift x v j : ℝ) : ℂ)
  smooth := a.smooth.mul (Complex.ofRealCLM.contDiff.comp
    ((proj j : Box n →L[ℝ] ℝ).contDiff.comp
      (c.lift_smooth.clm_apply (contDiff_const (c := v)))))
  compact := a.compact.mul_right
  good x hx := a.good x (tsupport_mul_subset_left hx)

theorem mul_zero (v : Box n) (j : Fin n) :
    (a.mul v j).f 0 = a.f 0 * (v j : ℂ) := by simp [mul, c.lift_zero]

def diff (v : Box n) : Window c where
  f x := fderiv ℝ a.f x v
  smooth := (a.smooth.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  compact := a.compact.fderiv_apply ℝ v
  good x hx := a.good x (tsupport_fderiv_apply_subset ℝ v hx)

def density (r : ℝ) (φ : 𝓢(Box n, ℂ)) (x : Box n) : ℂ := a.f (r • x) * φ x

theorem density_cont (r : ℝ) (φ : 𝓢(Box n, ℂ)) : Continuous (a.density r φ) :=
  (a.smooth.continuous.comp (show Continuous (fun x : Box n ↦ r • x) by fun_prop)).mul φ.continuous

theorem density_compact {r : ℝ} (hr : r ≠ 0) (φ : 𝓢(Box n, ℂ)) :
    HasCompactSupport (a.density r φ) := (a.compact.comp_smul hr).mul_right

theorem density_line (r : ℝ) (φ : 𝓢(Box n, ℂ)) (x v : Box n) :
    HasLineDerivAt ℝ (a.density r φ)
      (a.density r (∂_{v} φ) x + (r:ℂ) * (a.diff v).density r φ x) x v := by
  have h : HasDerivAt (fun t : ℝ ↦ a.f (r • (x + t • v)))
      (r • (a.diff v).f (r • x)) 0 := by
    have hx := (a.smooth.differentiable (by simp) (r • x)).hasFDerivAt.hasLineDerivAt (r • v)
    rw [map_smul] at hx
    simp only [smul_add, show ∀ t : ℝ, r • t • v = t • r • v from fun t ↦ smul_comm r t v]
    exact hx
  have hφ := (φ.hasFDerivAt x).hasLineDerivAt v
  have h' := h.mul hφ
  simp only [zero_smul, add_zero, Complex.real_smul] at h'
  simpa only [HasLineDerivAt, density, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    add_comm, mul_assoc] using! h'

end Window
end BMSZ.Howe.Scale
