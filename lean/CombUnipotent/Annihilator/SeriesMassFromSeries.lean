import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassZero

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Global additivity is sufficient for the rank identity on a chosen family of series. -/
theorem mass_from_series (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ Y ∈ l, Member I Z χ Y) :
    ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x := by
  intro i
  obtain ⟨l, t, ht⟩ := hl i
  exact ⟨l, t, ht, mass_zero R hz ha t⟩

end BMSZ.Counting.Continuation.AV.Packet
