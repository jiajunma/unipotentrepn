import CombUnipotent.Analysis.NativeRallisBlockMeasure

/-! # The radical dimension and the actual half-modulus exponent -/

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

open NativePlane (sign cases_sign power)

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
  rw [show MatrixCoordinates.inverse (MatrixCoordinates.inverse i) = i by
    simp [MatrixCoordinates.inverse]] at h
  exact h

open ContinuousLinearMap Siegel

theorem plane_axes :
    Radical.Axes (complexI p.E) (conjugationJ p.E p.J) (sign U) p.datum.sign := by
  let u := complexPlane p.E p.J cases_sign p.conj_square
  refine ⟨cases_sign,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change U.space.d.re = 1 ∨ U.space.d.re = -1
    rcases U.space.d_cases with h|h <;> simp [h]
  · exact ContinuousLinearMap.ext u.ii
  · exact ContinuousLinearMap.ext u.jj
  · exact ContinuousLinearMap.ext (fun x ↦ neg_eq_iff_eq_neg.mp (u.ji x).symm)
  · rw [← p.axis_I,p.op_orth]
  · rw [← p.axis_I,p.op_orth']
  · rw [← p.axis_J,p.op_orth]
  · rw [← p.axis_J,p.op_orth']

theorem dim_plane : Module.finrank ℝ (hilbertPlane p.Y).range = R.sig.dim := by
  have h := hilbertPlane_dim p.Y p.size
  rw [(WithLp.linearEquiv 2 ℝ (D×D')).finrank_eq,C₀.rank] at h
  omega

theorem rad_rank :
    (Module.finrank ℝ p.datum.rad : ℝ) =
      (R.sig.dim : ℝ) * (R.sig.dim - 2*p.datum.sign*sign U) / 8 := by
  rw [← p.dim_plane]
  apply p.plane_axes.rank
  intro X
  change ((∀ i, X*p.datum.dual i = p.datum.a i*X) ∧ _) ↔ _
  simp only [p.op_dual,← and_assoc]
  exact and_congr_left' (p.paper.commutant X)

theorem signs : p.datum.sign * sign U = (Polar.Lie.sign R.sig).re := by
  have e : R.space.ε = U.space.ε :=
    F.d.D₀.howe.symm.ε_eq.trans F.d.D'.howe.symm.ε_eq.symm
  rw [← R.native.matched.eps,e]
  change U.space.d.re * (U.space.ε * U.space.d).re = _
  rcases U.space.d_cases with h|h <;> simp [h]

theorem exponent (hn : 0 < R.sig.dim) : p.datum.exponent = power R.sig := by
  have hm : (R.sig.dim : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Siegel.Datum.exponent,p.rad_rank,p.dim_plane,NativePlane.power,
    ← p.signs]
  field_simp
  ring

theorem dim_X : 2 * Module.finrank ℂ p.X = R.sig.dim := by
  have h := p.E.finrank_eq
  rw [p.dim_plane,← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex] at h
  exact h

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
