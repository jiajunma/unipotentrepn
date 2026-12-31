import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerMembers
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Foundations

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

/-- The block assumption may be checked on the original induced pair. -/
theorem layer_block (f : L → HCModule S) (R : HCModule S → Ω → ℕ)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, (T a).Simple) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (hb : ∀ i, InBlock I Z χ (f i)) :
    ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x) := by
  intro i
  obtain ⟨k, p, hx, hsum⟩ := hl i
  exact ⟨k, p, layer_members p hx (hb i), hsum⟩

end BMSZ.Counting.Continuation.AV.Packet
