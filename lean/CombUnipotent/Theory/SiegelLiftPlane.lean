import CombUnipotent.Theory.SiegelLiftGrade

/-! # A real unit vector and its perpendicular in the native plane -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

theorem fixed_vector (hs : s = .B ∨ s = .D) (hn : 0 < R.sig.dim) :
    ∃ x : p.X, p.J x = x ∧ x ≠ 0 := by
  have hp : 0 < Module.finrank ℂ p.X := by have := p.dim_X; omega
  have : Nontrivial p.X := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : p.X)
  by_cases he : p.J x + x = 0
  · refine ⟨Complex.I • x,?_,smul_ne_zero Complex.I_ne_zero hx⟩
    rw [map_smulₛₗ,Complex.conj_I,eq_neg_of_add_eq_zero_left he,neg_smul,smul_neg,neg_neg]
  refine ⟨p.J x + x,?_,he⟩
  rw [map_add,p.conj_square,show NativePlane.sign U = 1 from involution p hs,one_smul,add_comm]

theorem fixed_unit (hs : s = .B ∨ s = .D) (hn : 0 < R.sig.dim) :
    ∃ x ∈ p.X, R.space.h x x = 1 ∧ R.space.J x = x := by
  obtain ⟨x,hj,hx⟩ := fixed_vector p hs hn
  have he : R.space.J x.val = x.val := congrArg Subtype.val hj
  obtain ⟨z,hz,hu⟩ := scale_unit R.space (show x.val ≠ 0 from fun h ↦ hx (Subtype.ext h))
  refine ⟨z • x.val,p.X.smul_mem _ x.prop,hu,?_⟩
  rw [map_smulₛₗ,hz,he]

theorem real_isotropic {x y : R.V} (hx : x ∈ p.X) (hy : y ∈ p.X) :
    (R.space.B x (R.space.J y)).re = 0 := by
  have hj := p.splitCoordinates.middle p.space p.form
  have hh := p.forms.plane_null p.space hj p.form (NativePlane.enc C₀ x) hx
    (NativePlane.enc C₀ y) hy
  rw [p.forms.ambient_form p.space hj p.form] at hh
  rw [← p.ambient]
  exact hh

theorem perpendicular {x y : R.V} (hx : x ∈ p.X) (hy : y ∈ p.X) :
    R.space.h x (R.space.L y) = 0 := by
  rw [ClassicalSpace.h,R.space.comm,R.space.B_L]
  have h := real_isotropic p (p.X.smul_mem Complex.I hx) hy
  apply Complex.ext
  · exact real_isotropic p hx hy
  simpa [Complex.mul_re] using h

end BMSZ.Theory.SiegelLift
