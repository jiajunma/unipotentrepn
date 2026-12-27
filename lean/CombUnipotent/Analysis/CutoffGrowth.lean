import CombUnipotent.Analysis.CutoffLimit

/-!
# The restriction margin in Construction Theorem 7.5

Write N for the dimension of the first space and M for the split residual
dimension. The split ambient dimension is 2N + M. We integrate the actual
product of the two majorants via the restricted Cartan test.
-/

noncomputable section
namespace BMSZ.Analysis.Cutoff

open MeasureTheory Function
variable {n m : ℕ} {G K : Type*} [MeasurableSpace G] [MeasurableSpace K]
  {dg : Measure G} {dk : Measure K} {s : Kind} {N M χ μ : ℝ}

theorem ambient_nu (s : Kind) (N M : ℝ) :
    s.nu (2*N+M) = s.nu N + (N+M) := by
  cases s <;> simp only [Kind.nu] <;> ring

theorem margin (s : Kind) (N M χ μ : ℝ) :
    -(N+M) < μ + exponent s (2*N+M) χ ↔ 2*|χ| - M/2 - s.mult < μ := by
  unfold exponent
  constructor <;> intro h <;> linarith

/-- External data for the restricted integrand. The bound for the first coefficient
is on its positive majorant. The bound for the second is on its spherical section.
Neither absolute convergence nor convergence of cutoffs is among the hypotheses. -/
structure Radial (dg : Measure G) (dk : Measure K) (s : Kind) (N M χ μ : ℝ) (n m : ℕ)
    (U : G → ℝ) (ρ : G → K → ℂ) where
  J : Coord n → ℝ
  Ξ : Coord n → ℝ
  Ξ' : Coord (n+m) → ℝ
  T : Cartan dg J
  density : Density s.alpha s.beta (s.nu N) J
  hc : HC s.alpha s.beta (s.nu N) Ξ
  ambient : HC s.alpha s.beta (s.nu (2*N+M)) Ξ'
  major : Coord n → ℝ
  bound : IsBounded s.mult μ Ξ major
  dominates : ∀ g, U g ≤ major (T.coord g)
  sectionAt : Coord (n+m) → K → ℂ
  restrict : ∀ g, spherical dk (ρ g) = spherical dk (sectionAt (pad m (T.coord g)))
  wal : ExpBound (growth s.alpha s.beta (s.nu (2*N+M)) (exponent s (2*N+M) χ))
    (fun t ↦ spherical dk (sectionAt t))

variable {U : G → ℝ} {ρ : G → K → ℂ}

theorem spherical_nonneg (dk : Measure K) (σ : K → ℂ) : 0 ≤ spherical dk σ :=
  integral_nonneg (fun k ↦ norm_nonneg (σ k))

theorem Radial.integrable [SFinite dk] (D : Radial dg dk s N M χ μ n m U ρ)
    (hμ : 2*|χ| - M/2 - s.mult < μ) (hu : Measurable U) (hu' : ∀ g, 0 ≤ U g)
    (hm : Measurable (uncurry ρ)) :
    Integrable (fun g ↦ U g * spherical dk (ρ g)) dg := by
  have hs : 0 < s.mult := by cases s <;> norm_num [Kind.mult]
  have hv := (isBounded_iff hs.le D.ambient).mpr D.wal
  have ha := D.ambient
  rw [ambient_nu] at ha
  have hv' (t : Coord (n+m)) := spherical_nonneg dk (D.sectionAt t)
  have he : Measurable (fun g ↦ spherical dk (ρ g)) :=
    (hm.norm.stronglyMeasurable.integral_prod_right' (ν := dk)).measurable
  have hi : Integrable (fun g ↦ ((U g * spherical dk (ρ g) : ℝ) : ℂ)) dg := by
    refine restricted_integral D.T D.density hs D.hc ha D.bound hv hv'
      ((margin s N M χ μ).mpr hμ) _ (Complex.continuous_ofReal.measurable.comp
        (hu.mul he)).aestronglyMeasurable
      (A := 1) zero_le_one ?_
    intro g
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hu' g) (spherical_nonneg dk _)),
      one_mul,D.restrict]
    exact mul_le_mul_of_nonneg_right (D.dominates g) (hv' _)
  exact hi.re

end BMSZ.Analysis.Cutoff
