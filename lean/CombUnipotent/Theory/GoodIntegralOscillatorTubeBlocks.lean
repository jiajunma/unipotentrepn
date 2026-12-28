import CombUnipotent.Theory.GoodIntegralOscillatorTubeRoot

/-! # Real skew blocks on the defining space give the graph derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open scoped Matrix
open SiegelLength (plane)
open SiegelGraph (Tangent)

open SiegelSeed

namespace Adapted
variable {D : Picture B n} (E : D.Adapted)

/-- The off-diagonal Lie algebra element in the defining representation.
Here the upper projection is the negative grade. -/
structure Blocks (E : D.Adapted) (i : Fin n) (c : ℂ) where
  path : ℝ → R.G
  direction : Direction path
  up : ∀ w r, HasDerivAt (fun t ↦ E.top ((rep R (path t)⁻¹).val w) r)
    ((-root i (conj c)).mulVec (E.bottom w) r) 0
  down : ∀ w r, HasDerivAt (fun t ↦ E.bottom ((rep R (path t)⁻¹).val w) r)
    ((root i c).mulVec (E.top w) r) 0

variable {i : Fin n} {c : ℂ} (g : E.Blocks i c) (x : R.native.K)

theorem block_tangent {T W : R.V →ₗ[ℂ] (Point (Fin n) → ℂ)}
    {Y : Matrix (Point (Fin n)) (Point (Fin n)) ℂ}
    (hd : ∀ w r, HasDerivAt (fun t ↦ T ((rep R (g.path t)⁻¹).val w) r)
      (Y.mulVec (W w) r) 0) :
    Tangent (fun t ↦ E.move T x (g.path t)) (Y * E.move W x 1) := by
  have he : Tangent (fun t ↦ E.block T (x.val * g.path t)) (Y * E.block W x.val) := by
    intro r j
    simp only [E.toFrame.entry,mul_inv_rev,map_mul,Matrix.mul_apply]
    exact hd ((rep R x.val⁻¹).val (E.basis (Pi.single j 1)).val) r
  have h := he.right (E.block E.bottom x.val)⁻¹
  rw [mul_assoc] at h
  simpa only [move,mul_one] using h

theorem above : Tangent (fun t ↦ E.move E.top x (g.path t)) (-root i (conj c)) := by
  have h := E.block_tangent g x g.up
  rwa [E.lower,mul_one] at h

theorem below : Tangent (fun t ↦ E.move E.bottom x (g.path t))
    (root i c * D.coords x) := by
  have h := E.block_tangent g x g.down
  rwa [E.upper] at h

end Adapted
end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
