import CombUnipotent.Analysis.OpenCellCompactCoordinatesStabilizer

/-! # The quarter-turn and the middle summand in the real polar metric -/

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

open scoped InnerProductSpace
open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

namespace SplitCoordinates
variable {C C' C₀ W F k} (a : F.SplitCoordinates C C' C₀ W k)

variable (hd : ∀ x y, W.d x y = M.form x y)
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a hd in
theorem quarter (x : U.V) : M.R (C'.e x) = C'.e (U.space.L x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨v,rfl⟩ := C'.e.surjective y
  change M.form (C'.e v) (C'.e x) = _
  rw [← hd,a.target,a.metric₂,ClassicalSpace.h,U.space.L_sq]
  have hr : (U.space.h (U.space.L x) v).re = (U.space.h v (U.space.L x)).re := by
    rw [← a.metric₂,← a.metric₂,real_inner_comm]
  rw [show (U.space.B (U.space.d • x) (U.space.J v)).re =
      (U.space.h (U.space.L x) v).re by rw [ClassicalSpace.h,U.space.L_sq],
    hr,ClassicalSpace.h,U.space.comm,U.space.B_L]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a hd in
theorem isometry (x y : D') : ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨x,rfl⟩ := C'.e.surjective x
  obtain ⟨y,rfl⟩ := C'.e.surjective y
  rw [a.quarter M hd,a.quarter M hd,a.metric₂,a.metric₂,
    ClassicalSpace.h,ClassicalSpace.h,U.space.comm,U.space.B_L]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a hd in
theorem middle (u : D) : ∃ y, M.R (Y.j u) = Y.j y := by
  obtain ⟨x,rfl⟩ := C.e.surjective u
  let y := C.e (A.space.L x)
  have he : ⟪y,y⟫_ℝ = ⟪C.e x,C.e x⟫_ℝ := by
    unfold y
    rw [a.metric₁,a.metric₁,ClassicalSpace.h,ClassicalSpace.h,A.space.comm,A.space.B_L]
  have he' : ⟪M.R (Y.j (C.e x)),Y.j y⟫_ℝ = ⟪C.e x,C.e x⟫_ℝ := by
    change M.form (Y.j y) (Y.j (C.e x)) = _
    have h := W.split y (C.e x) 0 0
    rw [map_zero,add_zero,add_zero] at h
    rw [← hd,h,a.metric₁]
    exact a.source (A.space.L x) x
  refine ⟨y,sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
  rw [inner_sub_left,inner_sub_right,inner_sub_right,a.isometry M hd,he',
    real_inner_comm (M.R (Y.j (C.e x))) (Y.j y),he',Y.j.inner_map_map,Y.j.inner_map_map,he]
  ring

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
