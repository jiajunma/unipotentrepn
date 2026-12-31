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

/-- Equivalence of simple pairs forces an overlap of ranks. -/
theorem column_overlap (R : HCModule S → Ω → ℕ)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (hx : Member I Z χ X)
    (hy : Member I Z χ Y)
    (e : HCModule.Equivalent X Y) :
    ∃ x, 0 < R X x ∧ 0 < R Y x := by
  obtain ⟨x, hxpos⟩ := hp X hx
  refine ⟨x, hxpos, ?_⟩
  rw [← he X Y hx hy e x]
  exact hxpos

end BMSZ.Counting.Continuation.AV.Packet
