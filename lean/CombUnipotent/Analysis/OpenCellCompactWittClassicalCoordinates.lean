import CombUnipotent.Analysis.OpenCellCompactWittClassicalStable

/-! # Target coordinates and the middle action from a native plane -/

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

def W : WittParabolic.Coordinates B₀ D Z (Bool × Bool) where
  j := p.j
  l := p.l
  a := C.ops p.metric₁
  b := C'.ops p.metric₂
  c := p.c
  M := C'.space p.metric₂
  size := p.size
  isometry := C'.rotate_metric p.metric₂
  middle x := ⟨C.rotate x,p.middle x⟩
  orth := p.orth
  null := p.null
  middle_op := p.inter
  flag_op := p.stable
  preserve := C'.preserve p.metric₂
  commute := C'.commute p.metric₂
  full := C'.full (C'.forms p.metric₂)
  cover := C'.small (F.phase k).target

theorem middleAction : p.W.Middle A₀ m₀ := by
  refine ⟨p.action,p.split,fun L hl hf ↦ C.full (C.forms p.metric₁) L hl (fun x y ↦ ?_)⟩
  rw [← p.pair,← p.pair]
  exact hf x y

theorem compactImage : p.W.CompactImage U.native.K.subtype := by
  intro g
  rw [← C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) p.metric₂ g]
  exact ⟨by rintro ⟨k,rfl⟩; exact k.prop,fun hg ↦ ⟨⟨g,hg⟩,rfl⟩⟩

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
