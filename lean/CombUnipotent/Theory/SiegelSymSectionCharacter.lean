import CombUnipotent.Theory.SiegelSymUnitaryFinite

/-! # The character on the compact parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open Fischer
open Tube (FiniteFunction star)
open SiegelSymmetric (Slot)
open MvPolynomial

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

/-- Restriction data needed before selecting the power of the determinant. -/
structure Twist (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ) where
  χ : R.native.K →* ℂ
  cont : Continuous χ
  agree : ∀ b : u.frame.native.large.comap R.native.K.subtype,
    Extension.restriction R.native.K.subtype (u.frame.native.char ψ) b = χ b.val

namespace GradeBasis
variable (e : GradeBasis R n)
variable (T : Twist u ψ) (b : Bool) (a : ℤ) (p : Polynomials n)

def point (u : F.Coordinates k) (b : Bool) (x : R.native.K) (j : Slot (Fin n)) :=
  star b (e.Z u x j.1 j.2)

def value (T : Twist u ψ) (b : Bool) (a : ℤ) (p : Polynomials n) (x : R.native.K) := T.χ x * star b (delta R x) ^ (-a) * eval (e.point u b x) p

theorem point_finite (u : F.Coordinates k) (b : Bool) (j : Slot (Fin n)) :
    FiniteFunction (fun x ↦ e.point u b x j) := by
  have h := e.graph_finite u j.1 j.2
  cases b
  · exact h
  exact h.conjugate

theorem finite : FiniteFunction (e.value T b a p) := by
  have hc : Continuous (delta R) := by
    change Continuous (fun x ↦ delta R x)
    simp only [delta_apply]
    exact (Quat.continuous R).pow _
  have he : FiniteFunction (fun x ↦ star b (delta R x) ^ (-a)) := by
    have h := Tube.FiniteFunction.character _ (SiegelFourier.cont (delta R) hc (-a))
    cases b
    · exact h
    simpa only [Tube.star,ite_true,SiegelFourier.power,MonoidHom.coe_mk,OneHom.coe_mk,
      map_zpow₀] using h.conjugate
  exact ((Tube.FiniteFunction.character _ T.cont).mul he).mul
    (Tube.FiniteFunction.polynomial (e.point_finite u b) p)

theorem covariant (y : u.frame.native.large.comap R.native.K.subtype) (x : R.native.K) :
    e.value T b a p (y.val*x) =
      Extension.restriction R.native.K.subtype (u.frame.native.char ψ) y * e.value T b a p x := by
  unfold value point
  rw [e.invariant u y.prop,map_mul,map_mul,e.delta_trivial u y.val y.prop,one_mul,T.agree]
  ring

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
