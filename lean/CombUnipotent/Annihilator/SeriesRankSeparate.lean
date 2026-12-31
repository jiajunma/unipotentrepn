import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankPoint

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Coordinate detection separates members of disjoint fibres. -/
theorem count_separate (f : L → HCModule S) (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (hm : ∀ i, Member I Z χ (f i))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N →
      HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (hb : ∀ i x, R (f i) x ≤ (if π x = i then 1 else 0)) :
    ∀ i j, HCModule.Equivalent (f i) (f j) → i = j := by
  intro i j e
  obtain ⟨x, hx⟩ := hp (f i) (hm i)
  have hxj : 0 < R (f j) x := by
    rw [← he (f i) (f j) (hm i) (hm j) e x]
    exact hx
  have hpi : π x = i := count_point π i x (R (f i) x) hx (hb i x)
  have hpj : π x = j := count_point π j x (R (f j) x) hxj (hb j x)
  exact hpi.symm.trans hpj

end BMSZ.Counting.Continuation.AV.Packet
