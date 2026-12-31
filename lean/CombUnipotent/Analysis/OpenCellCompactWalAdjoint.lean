import CombUnipotent.Analysis.OpenCellCompactWalDimension

/-! # The auxiliary inverse is the adjoint on the induction plane -/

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

open ContinuousLinearMap
theorem op_adjoint (i) : adjoint (p.datum.a i) = p.datum.a (MatrixCoordinates.inverse i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  change ⟪x.val,p.forms.aux i y.val⟫_ℝ =
    ⟪p.forms.aux (MatrixCoordinates.inverse i) x.val,y.val⟫_ℝ
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,p.forms.aux_apply,p.forms.aux_apply]
  symm
  apply congrArg₂ (· + ·)
  · have h := C.transpose p.metric₁ (MatrixCoordinates.inverse i) x.val.ofLp.1 y.val.ofLp.1
    rw [show MatrixCoordinates.inverse (MatrixCoordinates.inverse i) = i by
      simp [MatrixCoordinates.inverse]] at h
    exact h
  · have h := C'.transpose p.metric₂ (MatrixCoordinates.inverse i) x.val.ofLp.2 y.val.ofLp.2
    rw [show MatrixCoordinates.inverse (MatrixCoordinates.inverse i) = i by
      simp [MatrixCoordinates.inverse]] at h
    exact h

theorem op_dual (i) : p.datum.dual i = p.datum.a i := by
  change adjoint (p.datum.a (MatrixCoordinates.inverse i)) = _
  rw [p.op_adjoint]
  simp [MatrixCoordinates.inverse]

theorem op_orth (i) : adjoint (p.datum.a i) * p.datum.a i = 1 := by
  rw [p.op_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply WithLp.ofLp_injective
  change (C.gen p.metric₁ (MatrixCoordinates.inverse i) (C.gen p.metric₁ i x.val.ofLp.1),
      C'.gen p.metric₂ (MatrixCoordinates.inverse i) (C'.gen p.metric₂ i x.val.ofLp.2)) = x.val.ofLp
  rw [C.ops_inverse,C'.ops_inverse,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem op_orth' (i) : p.datum.a i * adjoint (p.datum.a i) = 1 := by
  rw [p.op_adjoint]
  have h := p.op_orth (MatrixCoordinates.inverse i)
  rw [p.op_adjoint] at h
  simpa only [MatrixCoordinates.inverse, Bool.not_not] using h

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
