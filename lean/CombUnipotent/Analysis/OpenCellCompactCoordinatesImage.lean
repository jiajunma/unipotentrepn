import CombUnipotent.Analysis.OpenCellCompactCoordinatesDiagonal

/-! # Full, compact and pointwise stabilizer images for classical groups -/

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

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem image : W.Image R.native.K.subtype F.ι where
  ambient := C₀.full a.forms
  compact t ht := ⟨⟨t,(C₀.compact a.metric t).mpr ht⟩,fun _ ↦ rfl⟩
  fixed t ht := by
    obtain ⟨h,he⟩ := a.lift_fixed t ht
    refine ⟨h,fun x ↦ ?_⟩
    have hp := a.action 1 h x
    rw [map_one,one_mul,map_one] at hp
    exact hp.trans (he x.1 x.2).symm

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem orthogonal : Orthogonal T R.native.K.subtype :=
  fun k ↦ (C₀.compact a.metric k).mp k.prop

include a in
omit [FiniteDimensional ℝ Z] in
theorem components (M : Hyperbolic.Space W.b) (hd : ∀ x y, W.d x y = M.form x y) :
    Diagonal.Components R.native.K.subtype T := by
  have := R.dk_compact
  have hk : {k : R.native.K | T (R.native.K.subtype k) = 1}.Finite :=
    (C₀.finite (F.phase k).large).preimage Subtype.val_injective.injOn
  exact W.components M hd a.image C₀.cont continuous_subtypeVal hk a.orthogonal

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
