import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnFirst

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

/-- Choose representatives within their own signed supports. -/
theorem column_representatives (f : L → HCModule S) (R : HCModule S → Ω → ℕ) (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x)) (ho : ∀ i, ∃ x, 0 < R (f i) x) : ∃ g : L → HCModule S, (∀ i, Member I Z χ (g i)) ∧ ∀ i x, R (g i) x ≤ R (f i) x := by
  have h : ∀ i, ∃ g : HCModule S, Member I Z χ g ∧ ∀ x, R g x ≤ R (f i) x := by
    intro i
    obtain ⟨k, hp, ht, hs⟩ := hl i
    exact column_first (T := T) (k := k) (X := f i) R ht (ho i) hs
  choose g hg using h
  exact ⟨g, fun i => (hg i).1, fun i x => (hg i).2 x⟩

end BMSZ.Counting.Continuation.AV.Packet
