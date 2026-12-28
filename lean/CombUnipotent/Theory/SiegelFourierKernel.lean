import CombUnipotent.Theory.SiegelFourierStabilizer

/-! # The determinant criterion on the actual parabolic in dimension four -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Diagonal.Forms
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

variable (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)

include F k hc in
theorem symmetric : R.space.ε = 1 := by
  rw [R.native.matched.eps,Polar.Lie.sign,Polar.Lie.diagonal,SiegelRankOne.large hc k F]
  rfl

def frame (hc : s = .Cstar) : SiegelSeed.Frame R.space where
  X := p.X
  hd := SiegelCircle.grading F hc k
  stable x hx := (p.J ⟨x,hx⟩).prop
  null x hx y hy := by
    have h := SiegelLift.perpendicular p hx (p.J ⟨y,hy⟩).prop
    change R.space.h x (R.space.L (R.space.J y)) = 0 at h
    rw [ClassicalSpace.h,R.space.comm,R.space.B_L,R.space.J_sq,symmetric (F := F) (k := k) hc,
      SiegelCircle.grading F hc k,one_mul,neg_one_smul,map_neg,neg_eq_zero] at h
    exact h
  split := SiegelSeed.complementary p

include hs hc hk in
theorem kernel (a : R.native.K) : a.val ∈ p.large ↔ SiegelRankOne.det R a = 1 := by
  have he : R.space.ε = 1 := symmetric (F := F) (k := k) hc
  have hr : finrank ℂ (Fock.P R.space) = 2 := SiegelCircle.grade_dim F hs hc hk k
  have h := stabilizer (frame p hc) he (g := R.native.defining.data.rep a.val) a.prop hr
  rw [Fock.posK_det (C := R.space) (R.native.defining.data.rep a.val) a.prop] at h
  exact (p.parabolic a.val).trans h

end BMSZ.Theory.SiegelFourier
