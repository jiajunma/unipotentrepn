import CombUnipotent.Analysis.OpenCellCompactWalConjugate

/-! # The scalar norm of the normalized character in minimal coordinates -/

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
  (hψ : Continuous ψ) (hn : 0 < R.sig.dim)

abbrev minimal (R : ClassicalGroup) := Native.axis R.matrix (H R) R.native.native

include hpow hn in
theorem induced_power (t : p.large) :
    ‖p.char ψ t‖ =
    ‖LinearMap.det (p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal t))‖ ^
        (power R.sig + χ) := by
  have h := hpow.induced p.forms p.space _ p.diagonal t
  rw [p.paper.det_power,add_div,← p.exponent hn]
  change _ = |(restriction p.diagonal t).det| ^ _
  rw [restriction_det]
  exact h

namespace Aligned
variable {p} (r : p.Aligned)
include hpow hn in
theorem value {g : R.G} {b : R.native.model.triangular}
    (hg : R.native.cover.proj g = b) :
    ‖p.char ψ ⟨_,r.conjugate hg⟩‖ =
    Real.exp (degree R.sig χ * ∑ i, (minimal R).H b i) := by
  rw [p.induced_power hpow hn,r.det_conjugate hg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),← Real.exp_mul]
  unfold degree minimal
  congr 1
  ring

end Aligned

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
