import CombUnipotent.Theory.SectionLine

/-! # Covariance of the lifted smooth section -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory
open Analysis.OpenCell.Compact.Extension (order)

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
    [TopologicalSpace G] {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action M}
    {χ : M →* ℂ} {t : Q →* M} {v : X.V}

open GLUnitary (twist line)
namespace Outer
variable {Y W : Action G} {u : H →* M} {τ : H →* ℂ}
    {S : Sections A (twist u τ X) Y}
    {R : Sections A (line (τ * χ.comp u)) W}

/-- Lift the scalar value using the compact vector, then transport
the vector by the compensated inducing action. -/
def preimage (R : Sections A (line (τ * χ.comp u)) W) (t : Q →* M)
    (X : Action M) (v : X.V) (w : W.V) (a : G) : X.V :=
  (show ℂ from R.realize w a) • frame A X χ t v a

variable (c : Coordinates S R t) (hv : Spherical X χ t K v)

include c hv in
theorem preimage_covariant (w : W.V) : Covariant S (preimage R t X v w) := by
  intro q a
  unfold preimage
  rw [R.covariance,hv.covariant]
  let r : ℂ := (Real.sqrt (A.δ q) : ℂ)
  let z : ℂ := R.realize w a
  let b := frame A X χ t v a
  change (r * (τ (R.levi q) * χ (u (R.levi q)) * z)) •
      ((χ (t q))⁻¹ • X.act (t q) b) =
    r • (τ (S.levi q) • X.act (u (S.levi q)) (z • b))
  rw [c.compatible,c.source,c.target,map_smul,← mul_smul,← mul_smul,← mul_smul]
  congr 1
  have hn : χ (t q) ≠ 0 := (χ.toHomUnits _).ne_zero
  field_simp

end Outer
end SmoothInduction

end BMSZ.Theory
