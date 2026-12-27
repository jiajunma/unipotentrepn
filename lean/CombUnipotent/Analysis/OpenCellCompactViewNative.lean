import CombUnipotent.Analysis.OpenCellCompactViewSections

/-! # Normalization and compact factorization for the ambient group -/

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

def char (ψ : p.large →* ℂ) :=
  p.forms.induce p.space (p.splitCoordinates.middle p.space p.form) p.diagonal ψ

theorem char_cont {ψ : p.large →* ℂ} (hψ : Continuous ψ) : Continuous (p.char ψ) :=
  p.forms.induce_continuous p.space (p.splitCoordinates.middle p.space p.form)
    p.diagonal C₀.cont hψ

theorem decompose (x : R.G) : ∃ t : p.large, ∃ k, x = t * R.native.K.subtype k :=
  p.forms.iwasawa p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image.compactFull x

theorem haar (dp : Measure p.large) [dp.IsHaarMeasure] (ψ : p.large →* ℂ) (t : p.large)
    (u : p.large → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x, u (x*t) ∂dp) =
      (‖p.char ψ t * p.char (reciprocal ψ) t‖₊ : ℝ≥0∞) * ∫⁻ x, u x ∂dp := by
  have ht := p.forms.proper_ambient p.space (p.splitCoordinates.middle p.space p.form)
    p.form p.splitCoordinates.image C₀.cont (C₀.finite (F.phase k).large).isCompact
  apply p.forms.normalized_haar p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image ht dp _ t u hu
  intro g
  rw [char,char,p.forms.induce_product p.space _ p.diagonal p.paper,
    Complex.norm_real,Real.norm_eq_abs,Diagonal.Forms.modulus,abs_abs]

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
