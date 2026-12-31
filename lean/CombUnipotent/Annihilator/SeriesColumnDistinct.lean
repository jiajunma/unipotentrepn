import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnIndex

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

/-- Simple representatives of different columns are inequivalent. -/
theorem column_distinct
    (f : L → HCModule S) (R : HCModule S → Ω → ℕ)
    (hd : ∀ i j x, 0 < R (f i) x → 0 < R (f j) x → i = j)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (g : L → HCModule S)
    (hm : ∀ i, Member I Z χ (g i))
    (hb : ∀ i x, R (g i) x ≤ R (f i) x) :
    ∀ i j, HCModule.Equivalent (g i) (g j) → i = j := by
  intro i j e
  exact column_index f R hd hp he i j (hm i) (hm j) e (hb i) (hb j)

end BMSZ.Counting.Continuation.AV.Packet
