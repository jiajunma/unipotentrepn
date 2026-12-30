import CombUnipotent.Theory.JAMSOrdinaryMinimal

/-! # The residual unitary assertion with the even genuine case retained -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest
open BMSZ.Theory.UnitaryLift

theorem remaining_unitary_iff_without_ordinary_minimal :
    RemainingUnitaryStatement ↔ ∀ (cv : Bool) (z : Signs), 0 < z.1 → 0 < z.2 → 3 ≤ z.1 + z.2 →
      (cv = true → (z.1 + z.2) % 2 = 0) → ∀ xs : DualPart, 2 ≤ xs.length →     (cv = false → xs
      ≠ [z.1+z.2-1,1]) →     ∀ X : Action (Unitary cv z), SpecialUnitary cv z xs X →
      Unitarizable X := by
  refine ⟨fun h cv z hp hq hn hcv xs hl _ ↦ h cv z hp hq hn hcv xs hl, ?_⟩
  intro h cv z hp hq hn hcv xs hl X hx
  refine h cv z hp hq hn hcv xs hl ?_ X hx
  intro hv he
  subst cv
  subst xs
  exact no_ordinary_minimal hn hx

end BMSZ.Theory.Paper.JAMS
