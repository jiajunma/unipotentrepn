import CombUnipotent.Theory.SiegelGraphRows
import CombUnipotent.Theory.GoodDirectionsLift
import CombUnipotent.Theory.GoodIntegralPlaneNative
import CombUnipotent.Theory.GoodIntegralSmoothAction

/-! # Matrix coefficients on a lifted real one-parameter subgroup -/

noncomputable section

namespace BMSZ.Theory.SiegelBlock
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

open Analysis.Polar.Lie GoodDirections GoodIntegral.Directional
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open scoped Matrix.Norms.Operator
open SiegelLength


variable (a : R.CoverData) (X : real R.space)

theorem entry (f : R.V →ₗ[ℂ] ℂ) (v : R.V) :
    HasDerivAt (fun t ↦ f ((rep R (GoodDirections.axis a X t)).val v))
      (f (X.val v)) 0 := by
  let l : End ℂ R.V →ₗ[ℂ] ℂ := f.comp (LinearMap.applyₗ v)
  let m := LinearMap.toContinuousLinearMap
    ((l.restrictScalars ℝ).comp (matrices R.space).symm.toLinearMap)
  have hm (Y : End ℂ R.V) : m (matrices R.space Y) = f (Y v) := by
    change f (((matrices R.space).symm (matrices R.space Y)) v) = _
    rw [AlgEquiv.symm_apply_apply]
  have hd := m.hasFDerivAt.comp_hasDerivAt 0 (GoodDirections.velocity a X)
  have he : m ∘ (R.native.represent ∘ GoodDirections.axis a X) =
      fun t ↦ f ((rep R (GoodDirections.axis a X t)).val v) := by
    funext t
    exact hm (rep R (GoodDirections.axis a X t)).val.toLinearMap
  rw [← hm X.val, ← he]
  exact hd

theorem inverse_entry (f : R.V →ₗ[ℂ] ℂ) (v : R.V) :
    HasDerivAt (fun t ↦ f ((rep R (GoodDirections.axis a X t)⁻¹).val v))
      (-f (X.val v)) 0 := by
  have hi (t : ℝ) : GoodDirections.axis a X (-t) = (GoodDirections.axis a X t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← (GoodDirections.direction a X).add, neg_add_cancel, (GoodDirections.direction a X).zero])
  have h := entry a X f v
  have hd := (show HasDerivAt _ _ (-(0:ℝ)) from by rw [neg_zero]; exact h).scomp
    (h := fun t ↦ -t) 0 (hasDerivAt_id' (0:ℝ)).neg
  simpa only [Function.comp_def,hi,neg_one_smul] using hd

end BMSZ.Theory.SiegelBlock
