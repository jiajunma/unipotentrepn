import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankSimple
import CombUnipotent.Annihilator.SeriesRankSeparate
import CombUnipotent.Annihilator.SeriesRankEquiv

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The finite-list classification uses actual composition series and the rank fibres alone. -/
theorem count_classify [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ Y ∈ l, Member I Z χ Y)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L)) :
    ∃ hm : ∀ i, Member I Z χ (f i), ∃ e : L ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  have hm : ∀ i, Member I Z χ (f i) :=
    count_simple f R π ho hz ha hl hr hp he h
  have hs := count_separate f R π hm hp he (fun i x => (hr i x).le)
  exact ⟨hm, count_equiv f hm hs h⟩

end BMSZ.Counting.Continuation.AV.Packet
