import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnNonempty
import CombUnipotent.Annihilator.SeriesColumnLower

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

/-- Choose a member supported inside a nonzero column. -/
theorem column_first (R : HCModule S → Ω → ℕ)
    (ht : ∀ a ∈ k, Member I Z χ (T a))
    (hx : ∃ x, 0 < R X x)
    (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R X x) :
    ∃ Y, Member I Z χ Y ∧ ∀ x, R Y x ≤ R X x := by
  have hk : k ≠ [] := column_nonempty (T := T) (k := k) R hx hs
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil k hk
  exact ⟨T a, ht a ha, column_lower (T := T) (k := k) R hs ha⟩

end BMSZ.Counting.Continuation.AV.Packet
