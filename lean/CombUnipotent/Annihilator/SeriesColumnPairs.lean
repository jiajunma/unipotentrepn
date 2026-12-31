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

/-- Two different occurrences in the list contribute at most one in total. -/
theorem column_pairs (R : HCModule S → Ω → ℕ)
    (hu : ∀ x, ((k.map T).map (fun Y => R Y x)).sum ≤ 1) :
    k.Pairwise (fun a b ↦ ∀ x, R (T a) x + R (T b) x ≤ 1) := by
  revert hu
  induction k with
  | nil =>
      intro hu
      simp
  | cons a k ih =>
      intro hu
      apply List.pairwise_cons.mpr
      constructor
      · intro b hb x
        have hb_le : R (T b) x ≤ ((k.map T).map (fun Y => R Y x)).sum :=
          column_occurs R (T := T) (k := k) hb x
        have h := hu x
        simp only [List.map_cons, List.sum_cons] at h
        exact Nat.le_trans (Nat.add_le_add_left hb_le _) h
      · apply ih
        intro x
        have h := hu x
        simp only [List.map_cons, List.sum_cons] at h
        exact Nat.le_trans (Nat.le_add_left _ _) h

end BMSZ.Counting.Continuation.AV.Packet
