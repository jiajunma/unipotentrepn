import CombUnipotent.Annihilator.PairSeries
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

/-- A full compact scalar action descends through a stable layer. -/
theorem layer_scalar
    (q : Wall.Factor X.M Y.M W W')
    (h : ∀ g (v : W'), X.action g v ∈ W')
    (e : ∀ g (v : W'), q.q ⟨X.action g v, h g v⟩ = Y.action g (q.q v))
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v) :
    ∀ z : Z, ∀ v, Y.action z.val v = χ z • v := by
  intro z v
  obtain ⟨w, rfl⟩ := q.surj v
  rw [← e z.val w]
  have hw : (⟨X.action z.val w, h z.val w⟩ : W') = χ z • w := by
    apply Subtype.ext
    simpa using hs z (w : X.M.V)
  rw [hw, map_smul]

end BMSZ.Counting.Continuation.AV.Packet
