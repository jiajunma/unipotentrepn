import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankInjective
import CombUnipotent.Annihilator.SeriesRankSurjective

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The list bijection uses the prescribed representatives. -/
theorem count_equiv [Finite L] (f : L → HCModule S)
    (hm : ∀ i, Member I Z χ (f i))
    (hf : ∀ i j, (f i).Equivalent (f j) → i = j)
    (h : ListBound I Z χ (Nat.card L)) :
    ∃ e : L ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  refine ⟨Equiv.ofBijective (fun i => toClass I Z χ (f i) (hm i))
    ⟨count_injective f hm hf, count_surjective f hm hf h⟩, ?_⟩
  intro i
  rfl

end BMSZ.Counting.Continuation.AV.Packet
