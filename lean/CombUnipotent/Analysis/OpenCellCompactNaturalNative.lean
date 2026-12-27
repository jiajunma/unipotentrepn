import CombUnipotent.Analysis.OpenCellCompactNaturalStar

/-! # The two determinant blocks of the native Siegel parabolic -/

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

include p in
theorem proper : IsProperMap T :=
  p.forms.proper_ambient p.space (p.splitCoordinates.middle p.space p.form)
    p.form p.splitCoordinates.image C₀.cont (C₀.finite (F.phase k).large).isCompact

def siegel : p.datum.Parabolic p.large :=
  p.forms.siegel p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image p.proper

theorem siegel_block (t : p.large) :
    p.siegel.A t = p.forms.block p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal t :=
  p.forms.siegel_block p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image p.proper t

theorem siegel_kernel (t : p.large) (h : p.siegel.T t = 1) : T t = 1 :=
  p.forms.origin_kernel p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image p.proper t h

theorem siegel_faithful (h : s ≠ .B) (t : p.large) (ht : p.siegel.T t = 1) : t = 1 :=
  Subtype.ext ((F.d k).linear C₀ (F.phase k) (by rwa [F.kind])
    ((p.siegel_kernel t ht).trans (map_one T).symm))

theorem opposite_square (hJ : p.paper.s = -1) (t : p.large) :
    reciprocal (p.siegel.root p.paper) t ^ 2 =
      (p.paper.complexBlock (p.forms.opposite p.space (p.splitCoordinates.middle p.space p.form)
        p.diagonal t)).det := by
  let x := p.forms.opposite p.space (p.splitCoordinates.middle p.space p.form) p.diagonal t
  have hu : IsUnit x.val := by
    rw [show x.val = p.siegel.low t from p.forms.opposite_low p.space
      (p.splitCoordinates.isometry p.space p.form) (p.splitCoordinates.middle p.space p.form)
      p.form p.diagonal p.splitCoordinates.image p.proper p.size t]
    exact (Units.mk _ _ (p.siegel.low_adj t) (p.siegel.adj_low t)).isUnit
  change p.siegel.root p.paper t⁻¹ ^ 2 = (p.paper.complexBlock x).det
  rw [map_inv,inv_pow,p.siegel.root_square p.paper hJ,← p.siegel.quaternionic_det p.paper hJ x hu]
  unfold x
  rw [p.forms.opposite_norm,p.siegel_block,Complex.ofReal_inv]
  exact congrArg Inv.inv (p.siegel.quaternionic_det p.paper hJ _
    (by rw [← p.siegel_block]; exact (p.siegel.topUnit t).isUnit)).symm

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
