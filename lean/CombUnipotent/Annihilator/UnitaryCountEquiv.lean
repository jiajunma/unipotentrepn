import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.UnitaryCountPartition
import CombUnipotent.Annihilator.UnitaryCountUpper
import CombUnipotent.Annihilator.SeriesRankBlockEquiv
import CombUnipotent.Unitary.MixedFibreFinite
import CombUnipotent.Unitary.MixedFibreShiftCount
import CombUnipotent.Unitary.MixedFibreOrbits

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.TypeA.Induction.Representative
variable {μ ν : YoungDiagram} {bs : DualPart} {pq : Signs}

/-- Each shifted painting represents one full compact pair class. -/
theorem unitary_equiv (B : Family)
    (ht : μ.colLens = glRaw ν.colLens bs)
    (f : Shifted ν bs.sum pq → HCModule S)
    (R : HCModule S → (Orbits (B.Q pq) μ) → ℕ)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l)
    (hb : ∀ i, InBlock I Z χ (f i))
    (hr : ∀ i x, R (f i) x = if (B.signedOrbits μ pq x).val.val ∈ support (shiftedSigns ν bs.sum pq i).val.val bs then 1 else 0)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (fixedList ν.colLens bs.sum pq).length) :
    ∃ hm : ∀ i, Member I Z χ (f i), ∃ e : Shifted ν bs.sum pq ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  letI : Finite (Shifted ν bs.sum pq) :=
    mixed_finite (ν := ν) (bs := bs) (pq := pq)
  obtain ⟨π, ho, hi⟩ := unitary_partition B ht f R hr
  refine count_block_equiv f R π ho hz ha hl hb ?_ hp he
    (unitary_upper (ν := ν) (bs := bs) (pq := pq) h)
  intro i x
  rw [hi i x]
  by_cases hx : π x = i
  · simp only [if_pos hx]
  · simp only [if_neg hx]

end BMSZ.Counting.Continuation.AV.Packet
