import CombUnipotent.Theory.SiegelDistributionBlock

/-! # The oscillator distribution at the origin -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open CompactFrame Heisenberg.Siegel
variable {n : ℕ} (k : K n) (T : Implementer n)

def evaluation : Model n →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ 0).comp <|
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Coord n) ℂ).comp
      (turnModel k).op.toContinuousLinearMap

theorem evaluation_vacuum : evaluation k (Vacuum.vector n) = Vacuum.vector n 0 := by
  change (turnModel k).op (Vacuum.vector n) 0 = _
  rw [show (turnModel k).op (Vacuum.vector n) = _ from action_fixed k]

theorem detects : evaluation k (Vacuum.vector n) ≠ 0 := by
  rw [evaluation_vacuum]
  exact norm_pos_iff.mp (gaussian_positive 0)

def amp := evaluation k (T.op (Vacuum.vector n)) / evaluation k (Vacuum.vector n)

variable (E : Canonical n) (hb : ∀ v, E.b v = 0) (h : E.Implements (moved k T))

theorem transported (v : Model n) :
    evaluation k (T.op v) = (moved k T).op ((turnModel k).op v) 0 := by
  change (turnModel k).op (T.op v) 0 =
    (turnModel k).op (T.op ((turnModel k).op.symm ((turnModel k).op v))) 0
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem amp_unique {z : ℂ} (hz : ∀ v, evaluation k (T.op v) = z * evaluation k v) :
    amp k T = z := by
  rw [amp,hz,mul_div_cancel_right₀ _ (detects k)]

include h hb in
theorem eigen (v : Model n) : evaluation k (T.op v) = amp k T * evaluation k v := by
  obtain ⟨z,_,hz⟩ := scalar E hb (moved k T) h
  have he (w) : evaluation k (T.op w) =
      z * HalfDensity.scalar (position E hb) * evaluation k w := by
    rw [transported,hz]
    rfl
  rw [amp_unique k T he,he]

include h hb in
theorem amp_diagonal (hc : ∀ v, E.c v = 0) :
    amp k T = T.value / ‖T.value‖ * HalfDensity.scalar (position E hb) := by
  apply amp_unique
  intro v
  rw [transported,phase_zero E hb hc _ h,moved_value]
  rfl

include h hb in
theorem amp_positive (hc : ∀ v, E.c v = 0) (hp : T.Positive) :
    amp k T = HalfDensity.scalar (position E hb) := by
  have hm : (moved k T).Positive := by
    obtain ⟨x,hx,ht⟩ := hp
    exact ⟨x,hx,(moved_value k T).trans ht⟩
  apply amp_unique
  intro v
  rw [transported,positive_zero E hb hc _ h hm]
  rfl

include h hb in
theorem amp_norm : ‖amp k T‖ = Real.sqrt |HalfDensity.jac (position E hb)| := by
  obtain ⟨z,hz,he⟩ := scalar E hb (moved k T) h
  have he' (w) : evaluation k (T.op w) =
      z * HalfDensity.scalar (position E hb) * evaluation k w := by
    rw [transported,he]
    rfl
  rw [amp_unique k T he',norm_mul,hz,one_mul,
    HalfDensity.scalar,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

end BMSZ.Theory.SiegelDistribution
