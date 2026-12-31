import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerScalar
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

/-- Every constituent retains the scalar action of the sector. -/
theorem layer_sector (p : PairSeries X T W k)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v) :
    ∀ a ∈ k, ∀ z : Z, ∀ v, (T a).action z.val v = χ z • v := by
  induction p with
  | nil =>
      intro a ha
      simp at ha
  | add prev le layer stable equiv ih =>
      intro a ha z v
      rcases List.mem_append.mp ha with ha' | ha'
      · exact ih a ha' z v
      · have hai : a = _ := List.mem_singleton.mp ha'
        subst a
        exact layer_scalar layer stable equiv hs z v

end BMSZ.Counting.Continuation.AV.Packet
