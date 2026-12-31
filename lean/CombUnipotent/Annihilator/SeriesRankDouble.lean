import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankLocated
import CombUnipotent.Annihilator.SeriesRankUnit
import CombUnipotent.Annihilator.SeriesPairSymm
import CombUnipotent.Annihilator.SeriesPairTrans

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Two simple factors in one fibre violate the coefficient bound. -/
theorem count_double [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (hm : ∀ i, Member I Z χ (f i))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (hb : ∀ i x, R (f i) x ≤ (if π x = i then 1 else 0))
    (h : ListBound I Z χ (Nat.card L))
    (i : L)
    (hx : Member I Z χ X)
    (hy : Member I Z χ Y)
    (hle : ∀ x, R X x + R Y x ≤ (if π x = i then 1 else 0)) :
    False := by
  have hxB : ∀ x, R X x ≤ (if π x = i then 1 else 0) := fun x =>
    le_trans (Nat.le_add_right _ _) (hle x)
  have hyB : ∀ x, R Y x ≤ (if π x = i then 1 else 0) := fun x =>
    le_trans (Nat.le_add_left _ _) (hle x)
  have eX : HCModule.Equivalent (f i) X :=
    count_located f R π hm hp he hb h i X hx hxB
  have eY : HCModule.Equivalent (f i) Y :=
    count_located f R π hm hp he hb h i Y hy hyB
  have eXY : HCModule.Equivalent X Y :=
    series_trans (series_symm eX) eY
  refine count_unit R hx hy hp he eXY ?_
  intro x
  by_cases hπ : π x = i
  · simpa [hπ] using hle x
  · have h0 : R X x + R Y x ≤ 0 := by
      simpa [hπ] using hle x
    omega

end BMSZ.Counting.Continuation.AV.Packet
