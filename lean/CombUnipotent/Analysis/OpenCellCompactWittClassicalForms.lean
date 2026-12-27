import CombUnipotent.Analysis.OpenCellCompactWittClassicalAmbient

/-! # The three defining coordinate systems recover the diagonal forms -/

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

def forms : Diagonal.Forms p.Y T (Bool × Bool) where
  u := C.realForm
  d := C'.realForm
  nondeg x h := by
    obtain ⟨y,hy⟩ := (C.operator p.metric₁).surjective x
    change C.rotate y = x at hy
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact (show ⟪x,x⟫_ℝ = 0 by simpa only [MatrixCoordinates.realForm,hy] using h y)
  zero y := inner_zero_right _
  split x y z w := (p.W.pair_plane x y z w).trans (p.pair x y)
  preserve := p.preserved
  a := C.ops p.metric₁
  b := C'.ops p.metric₂
  c := p.c
  commute := p.ambient_ops
  middle := p.inter
  iso := p.stable

def space : Hyperbolic.Space p.forms.b := C'.space p.metric₂

theorem form (x y) : p.forms.d x y = p.space.form x y := rfl

theorem splitCoordinates : F.SplitCoordinates C C' C₀ p.forms k :=
  ⟨p.decomposition,C.realForm_apply p.metric₁,C'.realForm_apply p.metric₂,p.metric₁,p.metric₂,
    ⟨(false,false),C.ops_false p.metric₁,C'.ops_false p.metric₂⟩,
    (true,false),C.ops_true p.metric₁,C'.ops_true p.metric₂⟩

theorem central (g) (hg : B₀ g = 1) : g ∈ p.par.R := p.W.kernel_levi g hg

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
