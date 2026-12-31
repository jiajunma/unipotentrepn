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

/-- The signed support of a column equals the union of the supports of its factors. -/
theorem column_partition (R : HCModule S → Ω → ℕ)
    (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R X x)
    (x : Ω) :
    0 < R X x ↔ ∃ a ∈ k, 0 < R (T a) x := by
  rw [← hs x]
  clear hs
  induction k with
  | nil => simp
  | cons a k ih =>
    simp only [List.map_cons, List.sum_cons]
    constructor
    · intro h
      by_cases ha : 0 < R (T a) x
      · exact ⟨a, by simp, ha⟩
      · have ht : 0 < ((k.map T).map (fun Y => R Y x)).sum := by omega
        obtain ⟨b, hb, hR⟩ := ih.mp ht
        exact ⟨b, by simp [hb], hR⟩
    · rintro ⟨b, hb, hR⟩
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · have ht := ih.mpr ⟨b, hb, hR⟩
        omega

end BMSZ.Counting.Continuation.AV.Packet
