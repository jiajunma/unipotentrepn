import CombUnipotent.Theory.SiegelCompactMultiply

/-! # The exponential of a real skew weight matrix is compact -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

open NormedSpace
open scoped Matrix.Norms.Operator

theorem powers (Q : Form ι b) (X : Matrix ι ι ℂ) (r : ℕ) :
    Q.sharp (X ^ r) = Q.sharp X ^ r := by
  induction r with
  | zero => rw [pow_zero,pow_zero,Q.value,Matrix.transpose_one,mul_one,Q.left]
  | succ r ih => rw [pow_succ,Q.reverse,ih,← pow_succ']

theorem exponential (Q : Form ι b) (X : Matrix ι ι ℂ) :
    Q.sharp (exp X) = exp (Q.sharp X) := by
  let e : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ :=
    { Q.sharp with invFun := Q.sharp, left_inv := Q.square, right_inv := Q.square }
  let f := e.toContinuousLinearEquiv
  change f (exp X) = _
  rw [exp_eq_tsum ℂ,f.map_tsum]
  apply tsum_congr
  intro r
  rw [map_smul]
  exact congrArg (_ • ·) (powers Q X r)

theorem compact_exp (Q : Form ι b) (X : Matrix ι ι ℂ)
    (hr : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X) (t : ℝ) :
    Isometry Q (exp (t • X)) := by
  have he : (exp (t • X))ᴴ = exp (t • Xᴴ) := by
    have hx : (exp (t • X))ᴴ = exp ((t • X)ᴴ) := star_exp _
    rw [hx,Matrix.conjTranspose_smul,star_trivial]
  constructor
  · rw [he,← hr,hs,smul_neg]
    exact (exp_add_of_commute (Commute.refl (t • X)).neg_left).symm.trans (by
      rw [neg_add_cancel,NormedSpace.exp_zero])
  rw [he,exponential,Q.value,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,
    ← Q.value,hr]

end BMSZ.Theory.SiegelCompact
