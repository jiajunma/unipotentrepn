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

/-- Distinct occurrences within one column have disjoint positive supports. -/
theorem column_disjoint (R : HCModule S → Ω → ℕ)
    (h : k.Pairwise (fun a b ↦ ∀ x, R (T a) x + R (T b) x ≤ 1)) :
    k.Pairwise (fun a b ↦ ∀ x, 0 < R (T a) x → R (T b) x = 0) := by
  refine h.imp ?_
  intro a b hab x hx
  have hsum := hab x
  omega

end BMSZ.Counting.Continuation.AV.Packet
