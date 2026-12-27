import CombUnipotent.Analysis.OpenCellCompactWalTransport

/-! # The standard parabolic and the compact conjugating element -/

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

structure Aligned where
  u : R.native.K
  equiv : p.X ≃ₗ[ℂ] X₀ R
  moves : ∀ x : p.X, (equiv x).val = rep R u x.val

theorem align (h : maximal R) : Nonempty p.Aligned := by
  obtain ⟨u,hu⟩ := p.standard h
  let f := ((rep R u).comp p.X.subtype).codRestrict (X₀ R) hu
  have hi : Function.Injective f := by
    have he (v) : rep R (u : R.G)⁻¹ (rep R u v) = v := by
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    intro x y hxy
    have hy : rep R u x.val = rep R u y.val := congrArg Subtype.val hxy
    exact Subtype.ext ((he _).symm.trans ((congrArg (rep R (u:R.G)⁻¹) hy).trans (he _)))
  exact ⟨u,LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (p.dim_equal h)).mp hi⟩,fun x ↦ rfl⟩

theorem parabolic (t : R.G) :
    t ∈ p.large ↔ ∀ x ∈ p.X, rep R t x ∈ p.X := by
  rw [Diagonal.Forms.parabolic p.diagonal]
  constructor
  · intro h x hx
    change enc C₀ (rep R t x) ∈ (hilbertPlane p.Y).range
    rw [← act]
    exact h _ hx
  · intro h v hv
    obtain ⟨x,rfl⟩ := (enc C₀).surjective v
    rw [act]
    exact h x hv

theorem block_apply (t : p.large) (x : p.X) :
    (p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal t) x).val = rep R t x.val := by
  apply (enc C₀).injective
  rw [← act]
  let f := restriction p.diagonal t
  change (p.E (p.E.symm (f (p.E x)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
