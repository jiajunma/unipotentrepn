import CombUnipotent.Analysis.OpenCellCompactWalIwasawa

/-! # Comparison with the Harish-Chandra spherical integral -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open BMSZ.Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open OpenCell.Compact.Wallach

theorem slack (R : ClassicalGroup) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : Coord R.sig.rank, ∀ v : R.matrix.compact,
      mass (hcoord R ((v:R.H) * R.native.model.torus t)) ≤ L + mass t := by
  obtain ⟨L,hL,hb⟩ := mass_bound R.matrix (H R) R.native.native R.native.matched
  refine ⟨L,hL,fun t v ↦ ?_⟩
  let x := (v:R.H) * R.native.model.torus t
  let D₀ := R.native.model.iwasawa
  exact hb (D₀.β x) t v (D₀.κ x)⁻¹ (eq_mul_inv_iff_mul_eq.mpr (D₀.reconstruct x))

theorem compare_average (R : ClassicalGroup) (χ : ℝ) (hm : maximal R)
    (hn : 0 < R.sig.dim) :
    letI := R.native.model.compact
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : Coord R.sig.rank,
      (∫ v : R.matrix.compact, density R χ ((v:R.H)*R.native.model.torus t)
          ∂probability R.matrix.compact) ≤
        Real.exp (budget R.sig χ * (L + mass t)) *
          R.native.model.spherical (R.native.model.torus t) := by
  let := R.native.model.compact
  let := R.native.model.count
  obtain ⟨L,hL,hb⟩ := slack R
  refine ⟨L,hL,fun t ↦ ?_⟩
  rw [R.native.model.integral,← integral_const_mul]
  let x := fun v : R.matrix.compact ↦ (v:R.H)*R.native.model.torus t
  have hx : Continuous x := continuous_subtypeVal.mul continuous_const
  have h := (half R.sig).continuous.comp ((continuous_hcoord R).comp hx)
  apply integral_mono
    (((continuous_density R χ).comp hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul h.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro v
  change density R χ (x v) ≤ _ * Real.exp (half R.sig (hcoord R (x v)))
  rw [density,← Real.exp_add,Real.exp_le_exp,add_comm]
  exact (parabolic_upper _ _ _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (hb t v) (budget_positive _ _ hm hn)) _)


def growthRate (R : ClassicalGroup) (χ : ℝ) : Coord R.sig.rank → ℝ :=
  growth R.sig.kind.alpha R.sig.kind.beta (R.sig.kind.nu R.sig.dim)
    (Cutoff.exponent R.sig.kind R.sig.dim χ)

/-- The spherical majorant in the principal series used by Proposition 7.5.
The total compact Haar mass is retained, with no normalization of `dk` required. -/
theorem wallach_exponent {χ : ℝ} (hm : maximal R) (hn : 0 < R.sig.dim) {ψ : p.large →* ℂ}
    (hpow : p.forms.HasExponent p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal p.paper ψ χ)
    (hψ : Continuous ψ) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ t ∈ Polar.ordered R.sig,
      (∫ u : R.native.K, p.weight ψ (u*axial R t) ∂R.dk) ≤
        c * poly n t * Real.exp (growthRate R χ t) := by
  obtain ⟨r⟩ := p.align hm
  obtain ⟨L,_,hb⟩ := compare_average R χ hm hn
  obtain ⟨c,hc,hest⟩ := R.native.model.estimate
  let b := budget R.sig χ
  have hp := scale_pos R
  refine ⟨R.dk.real Set.univ * Real.exp (b * L) * c,R.native.model.word.ps.length,
    by positivity,fun t ht ↦ ?_⟩
  rw [r.average hpow hψ hn]
  have h := mul_le_mul_of_nonneg_left ((hest t (Polar.ordered_subset _ ht)).2)
    (Real.exp_pos (b * (L + mass t))).le
  refine (mul_le_mul_of_nonneg_left ((hb t).trans h) hp.le).trans_eq ?_
  rw [show growthRate R χ t = b * mass t + -rho R.sig.kind.alpha R.sig.kind.beta
      (R.sig.kind.nu R.sig.dim) t from by unfold growthRate growth b budget; ring,
    Real.exp_add,mul_add b,Real.exp_add]
  ring

theorem wallach (hm : maximal R) (hn : 0 < R.sig.dim) {ψ : p.large →* ℂ}
    (hpow : p.forms.CharacterPower p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal p.paper ψ s)
    (hψ : Continuous ψ) : p.Wallach ψ := by
  exact p.wallach_exponent hm hn (hpow.exponent p.forms p.space _ p.diagonal p.paper ψ) hψ

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
