import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassSingle
import CombUnipotent.Annihilator.SeriesPairSingleton
import CombUnipotent.Annihilator.SeriesPairMember

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The factorwise hypotheses suffice for simplicity of each induction. -/
theorem mass_simple [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L)) :
    ∀ i, Member I Z χ (f i) := by
  intro i
  obtain ⟨l, t, ht, hs⟩ := hl i
  obtain ⟨Y, hY⟩ := mass_single (I := I) (Z := Z) (χ := χ) f R π ho hl hr hp he h i l ht hs
  subst l
  exact series_member (I := I) (Z := Z) (χ := χ) (series_singleton t) (ht Y (by simp))

end BMSZ.Counting.Continuation.AV.Packet
