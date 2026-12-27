import CombUnipotent.Analysis.OpenCellCompactWittClassicalPlaneComplex

/-! # The square of the native conjugation on the inducing plane -/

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

def sign (U : ClassicalGroup) := (U.space.ε * U.space.d).re

theorem epsilon_sign : U.space.ε * U.space.d = 1 ∨ U.space.ε * U.space.d = -1 := by
  apply sq_eq_one_iff.mp
  rw [mul_pow,pow_two,pow_two,U.space.ε_sq,U.space.d_sq,mul_one]

theorem cases_sign : sign U = 1 ∨ sign U = -1 := by
  rcases epsilon_sign (U := U) with h|h <;> simp [sign,h]

theorem sign_complex : (sign U : ℂ) = U.space.ε * U.space.d := by
  rcases epsilon_sign (U := U) with h|h <;> simp [sign,h]

theorem conj_square (x : p.X) : p.J (p.J x) = sign U • x := by
  have ha : A.space.ε * A.space.d = U.space.ε * U.space.d := by
    rw [A.native.matched.eps,A.native.matched.d,U.native.matched.eps,U.native.matched.d]
    simp only [Polar.Lie.sign,Polar.Lie.diagonal,Polar.Lie.grading,(F.d k).src,(F.d k).tgt]
  apply Subtype.ext
  change R.space.J (R.space.J x.val) = sign U • x.val
  apply (F.d k).space.e.injective
  rw [← Complex.coe_smul,sign_complex,map_smul,(F.d k).space.real,(F.d k).space.real]
  exact Prod.ext ((A.space.J_sq _).trans (congrArg (fun a : ℂ ↦ a • _) ha)) (U.space.J_sq _)

theorem star_sign (F : Family A U R s xs q) (k : Cases s xs) (hs : s = .Cstar ∨ s = .Dstar) : sign U = -1 := by
  unfold sign
  rw [U.native.matched.eps,U.native.matched.d]
  rcases hs with hs|hs <;> simp [Polar.Lie.sign,Polar.Lie.diagonal,Polar.Lie.grading,
    (F.d k).tgt,F.kind,hs,Kind.dual]

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
