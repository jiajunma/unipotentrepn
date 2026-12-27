import CombUnipotent.Analysis.OpenCellCompactWalReality

/-! # An equivariant complex isomorphism onto the positive weight space -/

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

abbrev H (R : ClassicalGroup) := R.native.matched.seed
abbrev X₀ (R : ClassicalGroup) := plus (H R)

def J₀ (R : ClassicalGroup) : X₀ R →ₗ⋆[ℂ] X₀ R where
  toFun x := ⟨R.space.J x,J_stable _ x.prop⟩
  map_add' x y := Subtype.ext (map_add R.space.J x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ R.space.J a x.val)

def maximal (R : ClassicalGroup) := 2 * R.sig.copies * R.sig.rank = R.sig.dim

theorem dim_X : 2 * Module.finrank ℂ p.X = R.sig.dim := by
  have h := p.E.finrank_eq
  rw [p.dim_plane,← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex] at h
  exact h

theorem dim_equal (h : maximal R) : Module.finrank ℂ p.X = Module.finrank ℂ (X₀ R) := by
  have e := p.dim_X
  unfold X₀
  rw [dim_plus]
  unfold maximal at h
  rw [mul_assoc] at h
  omega

theorem equivalent (h : maximal R) :
    ∃ e : p.X ≃ₗ[ℂ] X₀ R, ∀ x, e (p.J x) = J₀ R (e x) := by
  refine real_equiv p.J (J₀ R) _ cases_sign p.conj_square (fun x ↦ ?_) (p.dim_equal h)
  apply Subtype.ext
  change R.space.J (R.space.J x.val) = sign U • x.val
  have hd : R.space.d = U.space.d :=
    (F.d k).D₀.howe.symm.d_eq.trans (F.d k).D'.howe.symm.d_eq.symm
  have he : R.space.ε = U.space.ε :=
    (F.d k).D₀.howe.symm.ε_eq.trans (F.d k).D'.howe.symm.ε_eq.symm
  rw [R.space.J_sq,hd,he,← Complex.coe_smul,sign_complex]

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
