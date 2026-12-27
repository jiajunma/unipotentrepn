import CombUnipotent.Analysis.OpenCellCompactWittClassicalAction

/-! # Two orthogonal summands and a null flag in defining coordinates -/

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

/-- A middle isometric summand, an orthogonal null flag of the required
dimension and an action on the middle summand. The two auxiliary operators
are multiplication by the complex unit and the classical real structure. -/
structure NativePlane (F : Family A U R s xs q) (k : Cases s xs)
    (m₀ : A.G →* U.G) (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  j : D →ₗᵢ[ℝ] D'
  l : Z →ₗᵢ[ℝ] D'
  decomposition : ∀ x, C₀.e x =
    (C.e ((F.d k).space.e x).1,C'.e ((F.d k).space.e x).2)
  metric₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re
  metric₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re
  size : Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z
  orth : ∀ z u, ⟪l z,j u⟫_ℝ = 0
  null : ∀ z w, C'.realForm (l z) (l w) = 0
  pair : ∀ x y, C'.realForm (j x) (j y) = C.realForm x y
  middle_op : ∀ i x, C'.basic i (j x) = j (C.basic i x)
  flag_op : ∀ i z, ∃ w, C'.basic i (l z) = l w
  action : ∀ g x, B₀ (m₀ g) (j x) = j (A₀ g x)
  split : ∀ g v, (∀ u, ⟪v,j u⟫_ℝ = 0) → B₀ (m₀ g) v = v

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include p in
theorem flag_rank {v : MarkedCycle} (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    Module.finrank ℝ Z = 2 * kappa s xs.sum (q.1+q.2) := by
  have hs := p.size
  rw [C.rank,C'.rank,ActualMargins.Split.target (F.split h hv k)] at hs
  omega

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem middle (x : D) : C'.rotate (p.j x) = p.j (C.rotate x) := by
  have he : ⟪C'.rotate (p.j x),p.j (C.rotate x)⟫_ℝ = ⟪x,x⟫_ℝ :=
    (p.pair (C.rotate x) x).trans (C.rotate_metric p.metric₁ x x)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,C'.rotate_metric p.metric₂,he,
    real_inner_comm (C'.rotate (p.j x)) (p.j (C.rotate x)),he,
    p.j.inner_map_map,p.j.inner_map_map,C.rotate_metric p.metric₁]
  ring

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
