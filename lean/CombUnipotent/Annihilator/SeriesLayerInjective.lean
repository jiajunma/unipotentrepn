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

/-- A layer with zero lower submodule has injective quotient. -/
theorem layer_injective (q : Wall.Factor X.M Y.M ⊥ W') : Function.Injective q.q := by
  intro u v huv
  have hmem : (u - v).val ∈ (⊥ : Submodule ℂ X.M.V) :=
    (q.kernel (u - v)).mp (by rw [map_sub, huv, sub_self])
  have hzero : (u - v).val = 0 := hmem
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact hzero

end BMSZ.Counting.Continuation.AV.Packet
