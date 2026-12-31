import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerPacket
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

/-- The simultaneous series test needs only the ambient variety and central ideal. -/
theorem layer_support (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, (T a).Simple) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ha : ∀ i, Over ψ (f i).M.ann)
    (hz : ∀ i, ∀ z : Z, ∀ v, (f i).action z.val v = χ z • v)
    (hv : ∀ i, D.pbw.variety (f i).M.ann ⊆ D.pbw.variety I) :
    ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x) := by
  intro i
  obtain ⟨k, p, hx, hsum⟩ := hl i
  refine ⟨k, p, ?_, hsum⟩
  exact layer_packet (X := f i) (T := T) (W := ⊤) (k := k) p hx hc hu (ha i) (hz i) (hv i)

end BMSZ.Counting.Continuation.AV.Packet
