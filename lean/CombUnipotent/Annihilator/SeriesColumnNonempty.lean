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

/-- A positive rank forces a nonempty list of factors. -/
theorem column_nonempty (R : HCModule S → Ω → ℕ) (hx : ∃ x, 0 < R X x) (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R X x) : k ≠ [] := by
  intro hk
  subst k
  obtain ⟨x, hx⟩ := hx
  have h := hs x
  simp at h
  omega

end BMSZ.Counting.Continuation.AV.Packet
