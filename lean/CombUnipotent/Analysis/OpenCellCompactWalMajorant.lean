import CombUnipotent.Analysis.OpenCellCompactWalAverage

/-! # Construction Lemma 6.7 on the split native planes -/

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
open OpenCell.Compact.Wallach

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

include hψ hpow in
theorem lemma_6_7 (hm : maximal R) :
    IsBounded R.sig.kind.mult (Cutoff.exponent R.sig.kind R.sig.dim χ)
      R.native.profile (p.majorant ψ) ∧
    (∀ g, 0 < p.majorant ψ (R.native.coord g)) ∧
    ∀ (g : R.G) (u v : C(R.native.K,ℂ)),
      ‖Cutoff.pairing R.dk
        (Cutoff.translate (fun k ↦ p.char ψ (p.shift.factor g k)) (p.shift.action g).move u) v‖
        ≤ p.majorant ψ (R.native.coord g) * ‖u‖ * ‖v‖ := by
  refine ⟨p.majorant_bounded hpow hψ hm,p.majorant_pos hψ,fun g u v ↦ ?_⟩
  rw [majorant,← p.profile_eq hψ]
  exact compact_sup_bound _
    (p.shift.integrable continuous_subtypeVal (p.char_cont hψ) p.closed_large g) u v


include hψ hpow in
/-- The estimate on actual sections. The dual section enters only through
its restriction to the compact group. -/
theorem section_bound (hm : maximal R) (f : R.G → ℂ) (u v : C(R.native.K,ℂ))
    (hf : ∀ (t : p.large) (g : R.G), f (t * g) = p.char ψ t * f g)
    (hu : ∀ k : R.native.K, f k = u k) (g : R.G) :
    ‖Cutoff.pairing R.dk (fun k : R.native.K ↦ f (k * g)) v‖ ≤
      p.majorant ψ (R.native.coord g) * ‖u‖ * ‖v‖ := by
  have he : (fun k : R.native.K ↦ f (k * g)) =
      Cutoff.translate (fun k ↦ p.char ψ (p.shift.factor g k)) (p.shift.action g).move u := by
    funext k
    change f (R.native.K.subtype k * g) = _
    rw [← p.shift.factorization g k,hf,Subgroup.subtype_apply,hu]
    rfl
  rw [he]
  exact (p.lemma_6_7 hpow hψ hm).2.2 _ _ _

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
