import CombUnipotent.Analysis.OpenCellCompactWalAlign

/-! # The normalized character after conjugating the minimal factor -/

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

namespace Aligned
variable {p} (r : p.Aligned)

theorem back (x : R.V) (hx : x ∈ X₀ R) : rep R (r.u : R.G)⁻¹ x ∈ p.X := by
  obtain ⟨y,hy⟩ := r.equiv.surjective (⟨x,hx⟩ : X₀ R)
  have he : x = rep R r.u y.val := (congrArg Subtype.val hy).symm.trans (r.moves y)
  rw [he,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  exact y.prop

variable {g : R.G} {b : R.native.model.triangular} (hg : R.native.cover.proj g = b)
include hg in
theorem conjugate : (r.u : R.G)⁻¹ * g * r.u ∈ p.large := by
  rw [p.parabolic]
  intro x hx
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  apply r.back
  have hv : rep R r.u x ∈ X₀ R := by
    rw [← show (r.equiv ⟨x,hx⟩).val = rep R r.u x from r.moves _]
    exact (r.equiv ⟨x,hx⟩).prop
  have he : rep R g = op R.matrix b := congrArg (op R.matrix) hg
  rw [he]
  exact preserve R.matrix (H R) R.native.native b _ hv

include hg in
theorem det_conjugate :
    LinearMap.det (p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal
      ⟨_,r.conjugate hg⟩)) =
      (Real.exp (R.sig.kind.mult * ∑ i, (Native.axis R.matrix (H R) R.native.native).H b i) : ℂ) := by
  let t : p.large := ⟨_,r.conjugate hg⟩
  let L := p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal t)
  have e : r.equiv.conj L =
      (op R.matrix b).restrict (preserve R.matrix (H R) R.native.native b) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := r.equiv.surjective y
    apply Subtype.ext
    change (r.equiv (L (r.equiv.symm (r.equiv x)))).val = op R.matrix b (r.equiv x).val
    rw [LinearEquiv.symm_apply_apply,r.moves,r.moves]
    have he : op R.matrix b = rep R g := congrArg (op R.matrix) hg.symm
    rw [he,show (L x).val = rep R ((r.u:R.G)⁻¹*g*r.u) x.val from p.block_apply _ _,
      ← mul_apply_eq_comp,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      map_mul,mul_apply_eq_comp]
  exact (LinearMap.det_conj L r.equiv).symm.trans
    ((congrArg LinearMap.det e).trans (character R.matrix (H R) R.native.native b))

end Aligned

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
