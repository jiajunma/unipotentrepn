import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankSimple
import CombUnipotent.Annihilator.SeriesRankSeparate
import CombUnipotent.Annihilator.SeriesRankOnce

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Each member is isomorphic to a unique input pair. -/
theorem count_exhaustion [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ Y ∈ l, Member I Z χ Y)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L))
    (X : HCModule S) (hx : Member I Z χ X) :
    ∃! i, (f i).Equivalent X := by
  have hm := count_simple f R π ho hz ha hl hr hp he h
  have hs := count_separate f R π hm hp he (fun i x => le_of_eq (hr i x))
  exact count_once f hm hs h X hx

end BMSZ.Counting.Continuation.AV.Packet
