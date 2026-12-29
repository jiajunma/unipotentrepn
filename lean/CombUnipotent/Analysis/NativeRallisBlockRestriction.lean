import CombUnipotent.Analysis.NativeRallisBlockAlign

/-! # Restriction to the intrinsic maximal isotropic subspace -/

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

open BMSZ.Theory
theorem keeps (a : p.large) : SiegelSeed.Keeps p.nativeFrame.X (SiegelSeed.rep R a.val) :=
  (p.parabolic a.val).mp a.prop

theorem complex_block (a : p.large) :
    p.nativeFrame.block (p.keeps a) = p.paper.complexBlock (p.siegel.A a) := by
  rw [p.siegel_block]
  exact LinearMap.ext fun x ↦ Subtype.ext (p.block_apply a x).symm

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
