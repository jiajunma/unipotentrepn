import CombUnipotent.Theory.SiegelSeedPlane

/-! # The isotropic frame from the given doubled row -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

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

theorem complementary : IsCompl p.X (p.X.map R.space.L) := by
  have hh : Disjoint p.X (p.X.map R.space.L) := by
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    intro v hv
    obtain ⟨hx,y,hy,he⟩ := hv
    by_contra hn
    have ne : v ≠ 0 := by simpa using hn
    have hp := R.space.h_pos ne
    rw [← he] at hx hp
    rw [SiegelLift.perpendicular p hx hy,Complex.zero_re] at hp
    exact (lt_irrefl _ hp).elim
  have hY : finrank ℂ (p.X.map R.space.L) = finrank ℂ p.X :=
    R.space.inverter.val.finrank_map_eq p.X
  have h := Submodule.finrank_sup_add_finrank_inf_eq p.X (p.X.map R.space.L)
  have hr : finrank ℂ R.V = R.sig.dim := by
    rw [← R.space.gradingSignature_sum,R.native.matched.signature]
    rfl
  rw [hh.eq_bot,finrank_bot,add_zero,hY,← two_mul,p.dim_X] at h
  exact ⟨hh,codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (h.trans hr.symm))⟩

def nativeFrame : Frame R.space where
  X := p.X
  stable x hx := (p.J ⟨x,hx⟩).prop
  null x hx y hy := by
    have h := SiegelLift.perpendicular p hx (p.J ⟨y,hy⟩).prop
    change R.space.h x (R.space.L (R.space.J y)) = 0 at h
    rw [ClassicalSpace.h,R.space.comm,R.space.B_L,R.space.J_sq,map_smul,smul_eq_mul] at h
    have hn : R.space.ε * R.space.d ≠ 0 := by
      rcases R.space.ε_cases with he|he <;> rcases R.space.d_cases with hd|hd <;> simp [he,hd]
    exact (mul_eq_zero.mp h).resolve_left hn
  split := complementary p

def native (_hs : s = .B) : Frame R.space := nativeFrame p

end BMSZ.Theory.SiegelSeed
