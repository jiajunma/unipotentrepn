import CombUnipotent.Analysis.NativeRallisDilationGraph

/-! # Operator norm of the real map underlying a complex matrix -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]


theorem lin_cont : Continuous (lin (ι := ι)) := by
  let f : Matrix ι ι ℂ →ₗ[ℂ] ((ι → ℂ) →L[ℝ] (ι → ℂ)) :=
    { toFun := lin
      map_add' := fun M N ↦ by
        apply ContinuousLinearMap.ext
        intro x
        change (Matrix.toLin' (M+N)) x = Matrix.toLin' M x + Matrix.toLin' N x
        rw [map_add,LinearMap.add_apply]
      map_smul' := fun c M ↦ by
        apply ContinuousLinearMap.ext
        intro x
        change (Matrix.toLin' (c • M)) x = c • Matrix.toLin' M x
        rw [map_smul,LinearMap.smul_apply] }
  exact f.continuous_of_finiteDimensional

theorem norm_lin_smul (c : ℂ) (M : Matrix ι ι ℂ) :
    ‖lin (c • M)‖ = ‖c‖ * ‖lin M‖ := by
  have h : lin (c • M) = c • lin M := by
    apply ContinuousLinearMap.ext
    intro x
    change (Matrix.toLin' (c • M)) x = c • Matrix.toLin' M x
    rw [map_smul,LinearMap.smul_apply]
  rw [h,norm_smul]

theorem norm_lin_mul (M N : Matrix ι ι ℂ) :
    ‖lin (M * N)‖ ≤ ‖lin M‖ * ‖lin N‖ := by
  have h : lin (M * N) = (lin M).comp (lin N) := by
    apply ContinuousLinearMap.ext
    intro x
    change (M * N) *ᵥ x = M *ᵥ N *ᵥ x
    rw [Matrix.mulVec_mulVec]
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem adjugate_estimate (A M B : Matrix ι ι ℂ) (c : ℂ)
    (h : A * M = c • B) :
    ‖M.det‖ * ‖lin A‖ ≤ ‖c‖ * (‖lin B‖ * ‖lin M.adjugate‖) := by
  have he : M.det • A = c • (B * M.adjugate) := by
    rw [← Matrix.smul_mul,h.symm,Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,
      Matrix.mul_one]
  rw [← norm_lin_smul,he,norm_lin_smul]
  exact mul_le_mul_of_nonneg_left (norm_lin_mul _ _) (norm_nonneg _)

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
