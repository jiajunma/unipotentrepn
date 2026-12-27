import CombUnipotent.Analysis.OpenCellCompactViewLift

/-! # The full Cartan decomposition and radiality of the spherical multiplier -/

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

def axial (R : ClassicalGroup) (t : Coord R.sig.rank) : R.G :=
  (R.native.cover.onto (R.native.model.torus t)).choose

theorem project_axial (t) : R.native.cover.proj (axial R t) = R.native.model.torus t :=
  (R.native.cover.onto _).choose_spec

theorem kak (x : R.G) :
    ∃ a b : R.native.K, x = (a:R.G) * axial R (R.native.coord x) * b := by
  obtain ⟨a,b,h⟩ := (R.native.model.factors (R.native.cover.proj x)).2
  change R.native.cover.proj x = (a : R.H) * R.native.model.torus (R.native.coord x) * b at h
  obtain ⟨y,hy⟩ := R.native.cover.onto b
  let z := x*y⁻¹ * (axial R (R.native.coord x))⁻¹
  have hz : R.native.cover.proj z = a := by
    unfold z
    rw [map_mul,map_mul,map_inv,map_inv,project_axial,h,hy,mul_inv_cancel_right,mul_inv_cancel_right]
  refine ⟨⟨z,show R.native.cover.proj z ∈ R.matrix.compact from hz.symm ▸ a.prop⟩,
    ⟨y,show R.native.cover.proj y ∈ R.matrix.compact from hy.symm ▸ b.prop⟩,?_⟩
  simp only [z,inv_mul_cancel_right]

theorem ordered (x : R.G) : R.native.coord x ∈ Polar.ordered R.sig :=
  (R.native.model.factors (R.native.cover.proj x)).1

theorem radial (φ : R.G → ℝ) (hr : ∀ g, ∀ k : R.native.K, φ (g*k) = φ g)
    (g : R.G) :
    (∫ u : R.native.K, φ (u*g) ∂R.dk) =
    ∫ u : R.native.K, φ (u*axial R (R.native.coord g)) ∂R.dk := by
  obtain ⟨a,b,hab⟩ := kak g
  conv_lhs => enter [2,u]; rw [hab,← mul_assoc,hr,← mul_assoc]
  exact integral_mul_right_eq_self (fun u : R.native.K ↦ φ (u*axial R (R.native.coord g))) a

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
