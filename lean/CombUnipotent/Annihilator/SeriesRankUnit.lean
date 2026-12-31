import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Two equivalent detected simple factors cannot have total coefficient at most one. -/
theorem count_unit (R : HCModule S → Ω → ℕ)
    (hx : Member I Z χ X)
    (hy : Member I Z χ Y)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (e : HCModule.Equivalent X Y)
    (hle : ∀ x, R X x + R Y x ≤ 1) : False := by
  obtain ⟨x, hxpos⟩ := hp X hx
  have hxy : R X x = R Y x := he X Y hx hy e x
  have hbound := hle x
  omega

end BMSZ.Counting.Continuation.AV.Packet
