import CombUnipotent.Howe.PullGrowth
import CombUnipotent.Analysis.NativeRallisSourceHeight
import CombUnipotent.Analysis.SchwartzExterior
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Schwartz test functions on the defining matrix space

Use the same matrix and height as the source norm estimates.
Only the test function factors through the matrix projection.
No assumption on the action of the covering kernel is made.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
open BMSZ.Howe NativeCoordinates RallisRange.SourceNorms
open scoped SchwartzMap ContDiff NNReal

abbrev Matrices (A : ClassicalGroup) :=
  (standard A).Y →L[ℝ] (standard A).Y

abbrev Tests (A : ClassicalGroup) := 𝓢(Matrices A,ℂ)

def translate (A : ClassicalGroup) : A.G →* (Matrices A →L[ℝ] Matrices A) where
  toFun g := ContinuousLinearMap.mul ℝ (Matrices A) (matrixAction A g)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    change matrixAction A 1 * z = z
    rw [map_one,one_mul]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro z
    change matrixAction A (g*h) * z = matrixAction A g * (matrixAction A h * z)
    rw [map_mul,mul_assoc]

def tests (A : ClassicalGroup) : A.G →* (Tests A →L[ℂ] Tests A) := LinearPull.pull (translate A)

theorem tests_moderate (A : ClassicalGroup) : SmoothModerate A (tests A) :=
  LinearPull.moderate (A := A) (translate A)
    ((ContinuousLinearMap.mul ℝ (Matrices A)).continuous.comp (matrix_cont A))

theorem tests_apply {A : ClassicalGroup} (k g : A.G) (f : Tests A) :
    tests A k f (matrixAction A g) = f (matrixAction A (k⁻¹ * g)) := by
  rw [map_mul]
  rfl

theorem evaluation_bound (A : ClassicalGroup) (n : ℕ) :
    ∃ q : Seminorm ℂ (Tests A), Continuous q ∧ ∀ (g : A.G) (f : Tests A),
      OpenCell.Induction.height (matrixAction A) g ^ n * ‖f (matrixAction A g)‖ ≤ q f := by
  refine ⟨Heisenberg.Kernel.weight n 0,Heisenberg.Kernel.weight_cont _ _,fun g f ↦ ?_⟩
  have h := Heisenberg.Kernel.weight_bound (le_refl n) (le_refl 0) f (matrixAction A g)
  rw [norm_iteratedFDeriv_zero] at h
  exact h

theorem positive_test (A : ClassicalGroup) :
    ∃ f : Tests A, f (matrixAction A 1) = 1 ∧ ∀ z, 0 ≤ (f z).re := by
  let b : ContDiffBump (matrixAction A 1) := ⟨1,2,one_pos,by norm_num⟩
  have hc : HasCompactSupport (fun z ↦ (b z : ℂ)) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  exact ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff),
    (congrArg Complex.ofReal (b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le))).trans Complex.ofReal_one,fun z ↦ b.nonneg⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
