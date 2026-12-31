import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks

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

/-- The unit bound holds on the entire list of actual layers. -/
theorem column_total (R : HCModule S → Ω → ℕ)
    (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R X x)
    (ha : ∀ x, R X x ≤ 1) :
    ∀ x, ((k.map T).map (fun Y => R Y x)).sum ≤ 1 := by
  intro x
  exact (hs x).le.trans (ha x)

end BMSZ.Counting.Continuation.AV.Packet
