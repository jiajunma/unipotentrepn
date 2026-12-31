import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankBlockSimple
import CombUnipotent.Annihilator.SeriesRankSeparate
import CombUnipotent.Annihilator.SeriesPairRefl

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Identification of induction parameters by the full compact pair. -/
theorem count_block_distinct [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l)
    (hb : ∀ i, InBlock I Z χ (f i))
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L))
    (i j : L) :
    (f i).Equivalent (f j) ↔ i = j := by
  have hmem : ∀ k, Member I Z χ (f k) :=
    count_block_simple f R π ho hz ha hl hb hr hp he h
  have hbound : ∀ k x, R (f k) x ≤ (if π x = k then 1 else 0) := by
    intro k x
    exact le_of_eq (hr k x)
  constructor
  · intro hij
    exact count_separate f R π hmem hp he hbound i j hij
  · intro hij
    subst j
    exact series_refl (f i)

end BMSZ.Counting.Continuation.AV.Packet
