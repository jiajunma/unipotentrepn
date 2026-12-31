import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerSingle
import CombUnipotent.Annihilator.SeriesLayerSingleton
import CombUnipotent.Annihilator.SeriesPairMember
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

/-- The induced pairs are themselves simple with the prescribed sector. -/
theorem layer_simple [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L)) :
    ∀ i, Member I Z χ (f i) := by
  intro i
  obtain ⟨k, p, ht, hs⟩ := hl i
  obtain ⟨a, hk⟩ := layer_single (I := I) (Z := Z) (χ := χ) (T := T) f R π ho hl hr hp he h i k ht hs
  subst k
  exact series_member (I := I) (Z := Z) (χ := χ) (layer_singleton p) (ht a (by simp))

end BMSZ.Counting.Continuation.AV.Packet
