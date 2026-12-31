import CombUnipotent.Annihilator.UnitaryFactorOnce
import CombUnipotent.Annihilator.PairSeries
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

/-- Transport a property invariant under full compact equivalence from the shifted inputs. -/
theorem unitary_factor_transfer (B : Family)
    (ht : μ.colLens = glRaw ν.colLens bs)
    (f : Shifted ν bs.sum pq → HCModule S)
    (R : HCModule S → (Orbits (B.Q pq) μ) → ℕ)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x)
    (hr : ∀ i x, R (f i) x = if (B.signedOrbits μ pq x).val.val ∈ support (shiftedSigns ν bs.sum pq i).val.val bs then 1 else 0)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (fixedList ν.colLens bs.sum pq).length)
    (P : HCModule S → Prop) (hpull : ∀ M N : HCModule S, M.Equivalent N → P M → P N)
    (hf : ∀ i, P (f i))
    (X : HCModule S) (hx : Member I Z χ X) :
    P X := by
  obtain ⟨i, hi, _⟩ := unitary_factor_once B ht f R hl hr hp he h X hx
  exact hpull (f i) X hi (hf i)

end BMSZ.Counting.Continuation.AV.Packet
