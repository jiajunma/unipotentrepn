import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassSimple
import CombUnipotent.Annihilator.SeriesRankSeparate

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Even the factorwise rank hypothesis separates the actual pairs. -/
theorem mass_separate [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧ ∀ x, (l.map (fun Y => R Y x)).sum = R (f i) x)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L)) :
    ∀ i j, HCModule.Equivalent (f i) (f j) → i = j := by
  have hm := mass_simple f R π ho hl hr hp he h
  apply count_separate f R π hm hp he
  intro i x
  exact (hr i x).le

end BMSZ.Counting.Continuation.AV.Packet
