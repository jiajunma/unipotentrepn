import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnOccurs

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

/-- Each layer in a column is bounded by that column at every point. -/
theorem column_lower (R : HCModule S → Ω → ℕ) (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R X x) (hj : j ∈ k) : ∀ x, R (T j) x ≤ R X x := by
  intro x
  exact (column_occurs R hj x).trans (hs x).le

end BMSZ.Counting.Continuation.AV.Packet
