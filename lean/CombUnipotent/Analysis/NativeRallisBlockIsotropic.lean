import CombUnipotent.Analysis.NativeRallisBlockAxes

/-! # Intrinsic description of the large plane for the general split -/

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

open BMSZ.Theory Module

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
    rw [p.perpendicular hx hy,Complex.zero_re] at hp
    exact (lt_irrefl _ hp).elim
  have hY : finrank ℂ (p.X.map R.space.L) = finrank ℂ p.X :=
    R.space.inverter.val.finrank_map_eq p.X
  have h := Submodule.finrank_sup_add_finrank_inf_eq p.X (p.X.map R.space.L)
  have hr : finrank ℂ R.V = R.sig.dim := by
    rw [← R.space.gradingSignature_sum,R.native.matched.signature]
    rfl
  rw [hh.eq_bot,finrank_bot,add_zero,hY,← two_mul,p.dim_X] at h
  exact ⟨hh,codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (h.trans hr.symm))⟩

def nativeFrame : SiegelSeed.Frame R.space where
  X := p.X
  stable x hx := (p.J ⟨x,hx⟩).prop
  null x hx y hy := by
    have h := p.perpendicular hx (p.J ⟨y,hy⟩).prop
    change R.space.h x (R.space.L (R.space.J y)) = 0 at h
    rw [ClassicalSpace.h,R.space.comm,R.space.B_L,R.space.J_sq,map_smul,smul_eq_mul] at h
    have hn : R.space.ε * R.space.d ≠ 0 := by
      rcases R.space.ε_cases with he|he <;> rcases R.space.d_cases with hd|hd <;> simp [he,hd]
    exact (mul_eq_zero.mp h).resolve_left hn
  split := complementary p

include p in
theorem full_rank : NativePlane.maximal R := by
  have hs : SiegelSeed.Split R.space := SiegelSeed.split_iff_frame.mpr ⟨p.nativeFrame⟩
  have he := (SiegelSeed.split_iff_no_zero_weights R.native.matched).mp hs
  have hb := R.sig.weight_bound
  unfold NativePlane.maximal
  unfold Signature.zeroWeights at he
  omega

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
