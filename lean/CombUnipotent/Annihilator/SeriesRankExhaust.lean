import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankAdjoin
import CombUnipotent.Annihilator.SeriesRankFinite

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A separated family of the bounding size accounts for all simple pairs. -/
theorem count_exhaust [Finite L] (f : L → HCModule S)
    (hm : ∀ i, Member I Z χ (f i))
    (hf : ∀ i j, HCModule.Equivalent (f i) (f j) → i = j)
    (h : ListBound I Z χ (Nat.card L))
    (X : HCModule S) (hx : Member I Z χ X) :
    ∃ i, HCModule.Equivalent (f i) X := by
  classical
  by_contra hcon
  have hnot : ∀ i, ¬ HCModule.Equivalent (f i) X :=
    fun i hi => hcon ⟨i, hi⟩
  have hsep := count_adjoin f hf X hnot
  have hmem : ∀ i : Option L, Member I Z χ (i.elim X f) := by
    intro i
    cases i with
    | none => exact hx
    | some j => exact hm j
  have hcard : Nat.card (Option L) ≤ Nat.card L :=
    count_finite (I := I) (Z := Z) (χ := χ) (L := Option L)
      (n := Nat.card L) (f := fun i : Option L => i.elim X f)
      (h := h) (hm := hmem) (hf := hsep)
  letI : Fintype L := Fintype.ofFinite L
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hcard
  omega

end BMSZ.Counting.Continuation.AV.Packet
