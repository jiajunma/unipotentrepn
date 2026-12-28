import CombUnipotent.Theory.SiegelCompactExponential

/-! # Actual compact one-parameter subgroup in the prescribed covering -/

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

variable (E : SiegelWitt.Basis u Q) (r : R.CoverData)
  (X : Matrix ι ι ℂ) (hr : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X)

def path (t : ℝ) : R.native.K := compact E (compact_exp Q X hr hs t)

theorem action (a : R.native.K) (t) :
    E.Z (a * path E X hr hs t) = E.Z a * exp (t • X) :=
  SiegelRotation.translate E _ _

include r

theorem axis : Direction (path E X hr hs) := by
  have hc : Continuous (native u.sum) := u.C₃.cont.comp continuous_subtypeVal
  constructor
  · apply (embedding E u.sum r hc).isEmbedding.isInducing.continuous_iff.mpr
    have he : native u.sum ∘ path E X hr hs =
        fun t : ℝ ↦ affine E u.sum (matrix (exp (t • X))) := by
      funext t
      exact lift_matrix E u.sum _
    rw [he]
    let M : Matrix ι ι ℂ →ₗ[ℂ] (ι → ι → ℂ) := (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
    have hm : Continuous (SiegelGraph.matrix (ι := ι)) :=
      (LinearMap.toContinuousLinearMap M).continuous
    exact (SiegelRotation.smooth E u.sum).continuous.comp (hm.comp
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
  · apply Subtype.ext
    apply r.standard.faithful (SiegelComponent.linear E.hd)
    change rep R (compact E _).val = rep R 1
    rw [map_one]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [SiegelRotation.value,zero_smul,NormedSpace.exp_zero]
    exact SiegelRotation.unit E v
  intro s t
  apply Subtype.ext
  apply r.standard.faithful (SiegelComponent.linear E.hd)
  change rep R (compact E _).val = rep R ((compact E _).val * (compact E _).val)
  rw [map_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (rep R _).val v = (rep R _).val ((rep R _).val v)
  have he : exp ((s+t) • X) = exp (s • X) * exp (t • X) := by
    rw [add_smul]
    exact exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)
  rw [SiegelRotation.value,SiegelRotation.value,SiegelRotation.value,he]
  exact SiegelRotation.product E _ _ v

theorem direction : Direction (R.native.K.subtype ∘ path E X hr hs) := by
  have h := axis E r X hr hs
  exact ⟨continuous_subtypeVal.comp h.cont,by rw [Function.comp_apply,h.zero,map_one],
    fun s t ↦ by rw [Function.comp_apply,h.add,map_mul]; rfl⟩

end BMSZ.Theory.SiegelCompact
