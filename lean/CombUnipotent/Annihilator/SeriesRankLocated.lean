import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankSeparate
import CombUnipotent.Annihilator.SeriesRankExhaust
import CombUnipotent.Annihilator.SeriesRankPoint

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The detected representative at a bounded point is in its assigned fibre. -/
theorem count_located [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (hm : ∀ i, Member I Z χ (f i))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (hb : ∀ i x, R (f i) x ≤ (if π x = i then 1 else 0))
    (h : ListBound I Z χ (Nat.card L))
    (i : L)
    (X : HCModule S) (hx : Member I Z χ X)
    (hxB : ∀ x, R X x ≤ (if π x = i then 1 else 0)) :
    HCModule.Equivalent (f i) X := by
  have hsep : ∀ j k, HCModule.Equivalent (f j) (f k) → j = k :=
    count_separate f R π hm hp he hb
  obtain ⟨j, hjX⟩ := count_exhaust f hm hsep h X hx
  obtain ⟨x, hxpos⟩ := hp X hx
  have hjpos : 0 < R (f j) x := by
    rw [he (f j) X (hm j) hx hjX x]
    exact hxpos
  have hpxj : π x = j := count_point π j x (R (f j) x) hjpos (hb j x)
  have hpxi : π x = i := count_point π i x (R X x) hxpos (hxB x)
  have hji : j = i := hpxj.symm.trans hpxi
  rw [hji] at hjX
  exact hjX

end BMSZ.Counting.Continuation.AV.Packet
