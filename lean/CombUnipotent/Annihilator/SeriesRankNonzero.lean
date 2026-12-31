import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- All inducing pairs are nonzero by evaluation on a fibre. -/
theorem count_nonzero
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0)) :
    ∀ i, ¬ Subsingleton (f i).M.V := by
  intro i hi
  obtain ⟨x, hx⟩ := ho i
  have hval : R (f i) x = 1 := by
    rw [hr i x, if_pos hx]
  have hzero : R (f i) x = 0 := hz (f i) hi x
  omega

end BMSZ.Counting.Continuation.AV.Packet
