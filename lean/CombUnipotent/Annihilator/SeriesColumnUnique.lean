import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnLocated
import CombUnipotent.Annihilator.SeriesPairSymm
import CombUnipotent.Annihilator.SeriesPairTrans

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}

/-- All simple constituents of a fixed column are equivalent under the finite bound. -/
theorem column_unique [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hd : ∀ i j x, 0 < R (f i) x → 0 < R (f j) x → i = j)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N →
      HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (g : L → HCModule S)
    (hm : ∀ i, Member I Z χ (g i))
    (hb : ∀ i x, R (g i) x ≤ R (f i) x)
    (h : ListBound I Z χ (Nat.card L))
    (i : L)
    (hx : Member I Z χ X)
    (hy : Member I Z χ Y)
    (hs : ∀ x, R X x ≤ R (f i) x)
    (ht : ∀ x, R Y x ≤ R (f i) x) :
    HCModule.Equivalent X Y := by
  exact series_trans
    (series_symm (column_located f R hd hp he g hm hb h i hx hs))
    (column_located f R hd hp he g hm hb h i hy ht)

end BMSZ.Counting.Continuation.AV.Packet
