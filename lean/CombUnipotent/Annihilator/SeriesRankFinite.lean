import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A list bound applies to any finite parameter type. -/
theorem count_finite [Finite L] (f : L → HCModule S)
    {n : ℕ} (h : ListBound I Z χ n)
    (hm : ∀ i, Member I Z χ (f i))
    (hf : ∀ i j, (f i).Equivalent (f j) → i = j) :
    Nat.card L ≤ n := by
  letI : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L ≤ n := by
    apply h (Fintype.card L) (fun i => f ((Fintype.equivFin L).symm i))
    · intro i
      exact hm _
    · intro i j hij
      exact (Fintype.equivFin L).symm.injective (hf _ _ hij)
  rw [Nat.card_eq_fintype_card]
  exact hcard

end BMSZ.Counting.Continuation.AV.Packet
