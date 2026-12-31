import CombUnipotent.Annihilator.PairSeries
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

/-- Membership holds on the list of actual pairs with multiplicities. -/
theorem layer_images (ht : ∀ a ∈ k, Member I Z χ (T a)) :
    ∀ Y ∈ k.map T, Member I Z χ Y := by
  intro Y hY
  rcases List.mem_map.mp hY with ⟨a, ha, rfl⟩
  exact ht a ha

end BMSZ.Counting.Continuation.AV.Packet
