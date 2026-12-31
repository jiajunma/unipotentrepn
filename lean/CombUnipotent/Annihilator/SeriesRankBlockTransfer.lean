import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankBlockExhaustion

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- An isomorphism-invariant property passes from the list to all simple members. -/
theorem count_block_transfer [Finite L] (f : L → HCModule S)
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
    (P : HCModule S → Prop) (ht : ∀ M N : HCModule S, M.Equivalent N → P M → P N)
    (hf : ∀ i, P (f i))
    (X : HCModule S) (hx : Member I Z χ X) :
    P X := by
  obtain ⟨i, hi, -⟩ := count_block_exhaustion f R π ho hz ha hl hb hr hp he h X hx
  exact ht (f i) X hi (hf i)

end BMSZ.Counting.Continuation.AV.Packet
