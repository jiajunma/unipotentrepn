import CombUnipotent.Analysis.NativeRallisSplitPlane

/-!
# The averaged Iwasawa density on any split signature

This function depends on the real exponent. All choices of the
Siegel plane on the same cover have the same majorant.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit RootDensity BMSZ.Analysis.Positive
open MeasureTheory QuotientDual Topology
open OpenCell OpenCell.Compact OpenCell.Compact.Wallach OpenCell.Induction
open BMSZ.Analysis.Polar.Lie
open scoped Classical ENNReal Matrix.Norms.Operator
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace SplitPlane
open NativePlane
variable {R : ClassicalGroup} (D : SiegelSeed.Frame R.space)
open Cutoff RadialPolynomial Positive.ClassicalRoots

def mean (R : ClassicalGroup) (ν : ℝ) (t : Coord R.sig.rank) : ℝ :=
  ∫ k : R.native.K, density R ν (R.native.cover.proj (k.val * axial R t)) ∂R.dk

def averageMajorant (R : ClassicalGroup) (ν : ℝ) (t : Coord R.sig.rank) : ℝ :=
  if t ∈ Polar.ordered R.sig then mean R ν t else 0

theorem average_on (R : ClassicalGroup) (ν : ℝ) {t : Coord R.sig.rank}
    (ht : t ∈ Polar.ordered R.sig) :
    averageMajorant R ν t = mean R ν t := ite_eq_left ht

theorem continuous_mean_integrand (R : ClassicalGroup) (ν : ℝ) (t : Coord R.sig.rank) :
    Continuous fun k : R.native.K ↦ density R ν (R.native.cover.proj (k.val * axial R t)) :=
  (continuous_density R ν).comp (R.native.cover.cont.comp
    (continuous_subtypeVal.mul continuous_const))

theorem average_pos (ν : ℝ) (g : R.G) : 0 < averageMajorant R ν (R.native.coord g) := by
  rw [average_on R ν (ordered g)]
  exact (continuous_mean_integrand R ν _).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 1) (HasCompactSupport.of_compactSpace _) (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'

theorem average_eq (R : ClassicalGroup) (ν : ℝ) (t : Coord R.sig.rank) :
    letI := R.native.model.compact
    mean R ν t = R.dk.real Set.univ * ∫ v : R.matrix.compact,
      density R ν ((v:R.H)*R.native.model.torus t) ∂probability R.matrix.compact := by
  let := R.native.model.compact
  let := R.native.model.count
  let f (v : R.matrix.compact) :=
    density R ν ((v:R.H)*R.native.model.torus t)
  have hf : Continuous f := (continuous_density _ _).comp
    (continuous_subtypeVal.mul continuous_const)
  let φ := R.native.cover.proj.subgroupComap R.matrix.compact
  have hφ : Continuous φ := (R.native.cover.cont.comp continuous_subtypeVal).subtype_mk _
  have h : (∫ v, f v ∂probability R.matrix.compact) =
      ∫ u, f (φ u) ∂probability R.native.K := by
    rw [← R.native.cover.probability_map R.matrix.compact]
    exact integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable
  unfold mean
  conv_lhs => rw [NativePlane.scale R,integral_smul_measure,smul_eq_mul]
  change _ = (R.dk Set.univ).toReal * ∫ v, f v ∂probability R.matrix.compact
  rw [h]
  simp only [map_mul,project_axial]
  rfl

theorem mean_growth (R : ClassicalGroup) (ν : ℝ) (hm : maximal R) (hn : 0 < R.sig.dim) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ t ∈ Polar.ordered R.sig,
      averageMajorant R ν t ≤ c * poly n t * Real.exp (growthRate R ν t) := by
  obtain ⟨L,_,hb⟩ := compare_average R ν hm hn
  obtain ⟨c,hc,hest⟩ := R.native.model.estimate
  let b := budget R.sig ν
  have hp := scale_pos R
  refine ⟨R.dk.real Set.univ * Real.exp (b * L) * c,R.native.model.word.ps.length,
    by positivity,fun t ht ↦ ?_⟩
  rw [average_on R ν ht,average_eq]
  have h := mul_le_mul_of_nonneg_left ((hest t (Polar.ordered_subset _ ht)).2)
    (Real.exp_pos (b * (L + mass t))).le
  refine (mul_le_mul_of_nonneg_left ((hb t).trans h) hp.le).trans_eq ?_
  rw [show growthRate R ν t = b * mass t + -rho R.sig.kind.alpha R.sig.kind.beta
      (R.sig.kind.nu R.sig.dim) t from by unfold growthRate growth b budget; ring,
    Real.exp_add,mul_add b,Real.exp_add]
  ring

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
