import CombUnipotent.Theory.JAMSQuaternionMinimal

/-! # The remaining linear assertion without the impossible quaternionic family -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.Theory.UnitaryLift

theorem remaining_linear_iff_without_quaternion_minimal :
    RemainingLinearStatement ↔ (∀ (n : ℕ), 3 ≤ n → ∀ xs : DualPart, 2 ≤ xs.length → ∀ X : Action
      (RealGL n), SpecialA realMatrix xs X → Unitarizable X) ∧ (∀ (n : ℕ), 2 ≤ n → ∀ xs :
      DualPart, 2 ≤ xs.length → xs ≠ [n+n-1,1] → ∀ X : Action (QuaternionGL n), SpecialA
      quaternionMatrix xs X → Unitarizable X) := by
  refine ⟨fun h ↦ ⟨h.1, fun n hn xs hl _ ↦ h.2 n hn xs hl⟩, ?_⟩
  rintro ⟨hr, hq⟩
  refine ⟨hr, ?_⟩
  intro n hn xs hl X h
  by_cases hx : xs = [n+n-1,1]
  · subst xs
    exact (no_quaternion_minimal (by omega) h).elim
  · exact hq n hn xs hl hx X h

end BMSZ.Theory.Paper.JAMS
