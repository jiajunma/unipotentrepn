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

/-- Every occurrence is bounded by the full rank sum. -/
theorem column_occurs (R : HCModule S → Ω → ℕ) (hj : j ∈ k) (x : Ω) :
    R (T j) x ≤ ((k.map T).map (fun Y => R Y x)).sum := by
  revert hj
  induction k with
  | nil =>
      intro hj
      simp at hj
  | cons a k ih =>
      intro hj
      rw [List.mem_cons] at hj
      simp only [List.map_cons, List.sum_cons]
      rcases hj with hja | hjk
      · rw [hja]
        exact Nat.le_add_right _ _
      · exact (ih hjk).trans (Nat.le_add_left _ _)

end BMSZ.Counting.Continuation.AV.Packet
