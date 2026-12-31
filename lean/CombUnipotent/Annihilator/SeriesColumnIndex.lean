import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnOverlap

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

/-- No simple is common to disjoint columns. -/
theorem column_index
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hd : ∀ i j x, 0 < R (f i) x → 0 < R (f j) x → i = j)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (i j : L)
    (hx : Member I Z χ X)
    (hy : Member I Z χ Y)
    (e : X.Equivalent Y)
    (hs : ∀ x, R X x ≤ R (f i) x)
    (ht : ∀ x, R Y x ≤ R (f j) x) : i = j := by
  obtain ⟨x, hx', hy'⟩ := column_overlap R hp he hx hy e
  exact hd i j x (lt_of_lt_of_le hx' (hs x)) (lt_of_lt_of_le hy' (ht x))

end BMSZ.Counting.Continuation.AV.Packet
