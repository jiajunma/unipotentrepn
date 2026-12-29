import CombUnipotent.Analysis.NativeRallisBlockIwasawa

/-! # The coefficient majorant on all Section 7.2 block diagrams -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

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
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

open BMSZ.Analysis.Polar.Lie OpenCell.Compact.Wallach
open NativePlane (maximal budget positive_multiplicity axial)

open scoped Matrix.Norms.Operator
open NativePlane (growthRate scale_pos compare_average)

theorem wallach_exponent {χ : ℝ} (hm : maximal R) (hn : 0 < R.sig.dim) {ψ : p.large →* ℂ}
    (hpow : p.forms.HasExponent p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal p.paper ψ χ)
    (hψ : Continuous ψ) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ t ∈ Polar.ordered R.sig,
      (∫ u : R.native.K, p.weight ψ (u*axial R t) ∂R.dk) ≤
        c * poly n t * Real.exp (growthRate R χ t) := by
  obtain ⟨r⟩ := p.align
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
      (R.sig.kind.nu R.sig.dim) t from by unfold NativePlane.growthRate growth b NativePlane.budget; ring,
    Real.exp_add,mul_add b,Real.exp_add]
  ring

variable {ψ : p.large →* ℂ}
  {χ : ℝ}
  (hpow : p.forms.HasExponent p.space (p.splitCoordinates.middle p.space p.form)
    p.diagonal p.paper ψ χ)
  (hψ : Continuous ψ)

def majorant (ψ : p.large →* ℂ) (t : Coord R.sig.rank) : ℝ :=
  Cutoff.spherical R.dk (p.profile ψ t)

include hψ in
theorem majorant_pos (g : R.G) : 0 < p.majorant ψ (R.native.coord g) := by
  rw [majorant,← p.profile_eq hψ]
  apply spherical_pos (p.shift.integrable continuous_subtypeVal (p.char_cont hψ) p.closed_large g)
  intro u
  exact ((Group.isUnit _).map (p.char ψ)).ne_zero

include hψ hpow in
theorem majorant_bounded (hm : maximal R) :
    IsBounded R.sig.kind.mult (Cutoff.exponent R.sig.kind R.sig.dim χ)
      R.native.profile (p.majorant ψ) := by
  apply (isBounded_iff (μ := Cutoff.exponent R.sig.kind R.sig.dim χ)
    (positive_multiplicity R.sig).le R.native.hc).mpr
  change ExpBound (growthRate R χ) (p.majorant ψ)
  by_cases hn : 0 < R.sig.dim
  · obtain ⟨c,n,hc,h⟩ := p.wallach_exponent hm hn hpow hψ
    refine ⟨c,n,hc,fun t ↦ ?_⟩
    by_cases ht : t ∈ Polar.ordered R.sig
    · rw [majorant,p.profile_on ht]
      exact h t ht
    · have hh : p.majorant ψ t = 0 := by simp [majorant,Cutoff.spherical,profile,ht]
      rw [hh]
      exact mul_nonneg (mul_nonneg hc.le (poly_nonneg _ _)) (Real.exp_pos _).le
  · have hr : R.sig.rank = 0 := by
      have := R.sig.weight_bound
      have hc : 0 < R.sig.copies := by
        unfold Signature.copies
        cases R.sig.kind <;> norm_num
      by_contra h
      have hp : 0 < 2 * R.sig.copies * R.sig.rank := by positivity
      omega
    let t := R.native.coord 1
    have h₁ := p.majorant_pos hψ 1
    have h₂ := Real.exp_pos (growthRate R χ t)
    refine ⟨p.majorant ψ t / Real.exp (growthRate R χ t),0,div_pos h₁ h₂,fun x ↦ ?_⟩
    have he : x = t := by
      funext i
      exact (show False by have := i.isLt; omega).elim
    rw [he,poly,pow_zero,mul_one,div_mul_cancel₀ _ h₂.ne']

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
