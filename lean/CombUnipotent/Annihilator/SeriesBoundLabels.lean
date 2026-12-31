import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundExact
import CombUnipotent.Annihilator.SeriesBoundCover

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- The simple sector labels and the full compact classes are canonically equivalent. -/
theorem bound_labels (T : RealLabels S Γ) :
    ∃ e : {i : Γ // InBlock I Z χ (T.obj i)} ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (T.obj i.val) ⟨T.simple i.val, i.property⟩ := by
  let f : {i : Γ // InBlock I Z χ (T.obj i)} → Classes I Z χ :=
    fun i => toClass I Z χ (T.obj i.val) ⟨T.simple i.val, i.property⟩
  refine ⟨Equiv.ofBijective f ⟨bound_exact (I := I) (Z := Z) (χ := χ) T,
    bound_cover (I := I) (Z := Z) (χ := χ) T⟩, ?_⟩
  intro i
  rfl

end BMSZ.Counting.Continuation.AV.Packet
