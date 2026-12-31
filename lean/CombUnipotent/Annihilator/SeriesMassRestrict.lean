import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassCons
import CombUnipotent.Annihilator.SeriesMassEmpty

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Only exact sequences with constituents in the packet are needed. -/
theorem mass_restrict (R : HCModule S → Ω → ℕ)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ (U X Y : HCModule S) (k : List (HCModule S)), Short U X Y → Member I Z χ Y → Series U k → (∀ V ∈ k, Member I Z χ V) → ∀ x, R Y x + R U x = R X x)
    (t : Series X l)
    (ht : ∀ Y ∈ l, Member I Z χ Y) :
    ∀ x, ((l).map (fun Y => R Y x)).sum = R X x := by
  revert ht
  induction t with
  | nil X hsub =>
      intro _ x
      rw [mass_empty R x, hz X hsub x]
  | @cons U X Y l e s t ih =>
      intro ht x
      have hY : Member I Z χ Y := ht Y (List.mem_cons.mpr (Or.inl rfl))
      have htl : ∀ V ∈ l, Member I Z χ V := fun V hV => ht V (List.mem_cons.mpr (Or.inr hV))
      rw [mass_cons (Y := Y) (l := l) R x, ih htl, ha U X Y l e hY t htl x]

end BMSZ.Counting.Continuation.AV.Packet
