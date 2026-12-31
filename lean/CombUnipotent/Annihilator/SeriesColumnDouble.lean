import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnUnique
import CombUnipotent.Annihilator.SeriesRankUnit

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

/-- Two contributions to a multiplicity one column contradict the count. -/
theorem column_double [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hd : ∀ i j x, 0 < R (f i) x → 0 < R (f j) x → i = j)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (g : L → HCModule S)
    (hm : ∀ i, Member I Z χ (g i))
    (hb : ∀ i x, R (g i) x ≤ R (f i) x)
    (h : ListBound I Z χ (Nat.card L))
    (ha : ∀ i x, R (f i) x ≤ 1)
    (i : L)
    (hx : Member I Z χ X)
    (hy : Member I Z χ Y)
    (hle : ∀ x, R X x + R Y x ≤ R (f i) x) :
    False := by
  refine count_unit R hx hy hp he ?_ ?_
  · refine column_unique f R hd hp he g hm hb h i hx hy ?_ ?_
    · intro x
      have h' := hle x
      omega
    · intro x
      have h' := hle x
      omega
  · intro x
    exact (hle x).trans (ha i x)

end BMSZ.Counting.Continuation.AV.Packet
