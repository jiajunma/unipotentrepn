import CombUnipotent.Theory.SiegelSeedData
import CombUnipotent.Theory.SiegelLengthBound

/-! # A single normalized Siegel series with no reference to a lift -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual

/-- The rank records the positive *complex* grade, including in the
quaternionic cases. -/
def rank (s : Kind) (k : ℕ) : ℕ :=
  match s with
  | .B | .D => k - 1
  | .C | .M => k + 1
  | .Cstar | .Dstar => k

/-- Doubling an odd orthogonal space gives an even orthogonal target. -/
def target (s : Kind) : Kind := if s = .M then .D else s.dual

structure Admitted (R : ClassicalGroup) (s : Kind) (k : ℕ) : Prop where
  size : 2 ≤ k
  parity : k % 2 = if s = .B then 1 else 0
  kind : R.sig.kind = target s
  split : R.sig.p = rank s k ∧ R.sig.q = rank s k
  cover : R.CoverData

/-- A maximal isotropic subspace stable under the real or quaternionic structure
and the determinant of its stabilizer on the subspace itself. -/
structure Plane (R : ClassicalGroup) where
  frame : SiegelSeed.Frame R.space
  P : Subgroup R.G
  stabilizes : ∀ g, g ∈ P ↔ Keeps frame.X (rep R g)
  det : P →* ℂ
  determinant : ∀ t : P, LinearMap.det (frame.block ((stabilizes t.val).mp t.prop)) = det t

namespace Plane
variable {R : ClassicalGroup} (D : Plane R)

/-- The normalized inducing characters in (7.21), all measured on the
same plane. The dual isotropic block contributes the inverse determinant. -/
structure Character (s : Kind) (ψ : D.P →* ℂ) : Prop where
  continuous : Continuous ψ
  genuine : s = .B → ∀ t : D.P, rep R t.val = 1 → t ≠ 1 → ψ t = -1
  power : ∀ t : D.P, match s with
    | .B => ψ t ^ 4 = 1
    | .D => ψ t ^ 2 = 1
    | .C | .M => ψ t = 1
    | .Cstar => ψ t ^ 2 = D.det t
    | .Dstar => ψ t ^ 2 = (D.det t)⁻¹

/-- A complete smooth compact picture. The right translation action
uses the character times the square root of the modular character. -/
structure Series (ψ ν : D.P →* ℂ) (L : Sections R) where
  normalized : ∀ t : D.P, ν t = ((‖D.det t‖ ^ NativePlane.power R.sig : ℝ) : ℂ) * ψ t
  compact : L.X →L[ℂ] C(R.native.K,ℂ)
  injective : Function.Injective compact
  full : FullScalar compact (D.P.comap R.native.K.subtype)
    (Extension.restriction R.native.K.subtype ν) (Extension.smooth {d | Direction d})
  formula : ∀ (x : L.X) (t : D.P) (a : R.native.K),
    compact (L.τ (t.val * R.native.K.subtype a) x) 1 = ν t * compact x a

end Plane

/-- The classical input concerns one principal series on the indicated
real group. It asserts only the upper bound on closed composition length. -/
def LengthAt (R : ClassicalGroup) : Prop :=
  ∀ {s : Kind} {k : ℕ} (D : Plane R)
    (ψ ν : D.P →* ℂ) (L : Sections R), Admitted R s k → D.Character s ψ →
    D.Series ψ ν L → AtMost L.τ (width s k ψ)

/-- The length theorem on all the ambient groups. -/
def PrincipalLength : Prop := ∀ {R : ClassicalGroup}, LengthAt R

end BMSZ.Theory.SiegelLength
