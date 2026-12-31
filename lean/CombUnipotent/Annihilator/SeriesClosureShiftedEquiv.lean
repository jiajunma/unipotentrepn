import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureSums
import CombUnipotent.Annihilator.UnitaryFactorEquiv

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.TypeA.Induction.Representative
variable {μ ν : YoungDiagram} {bs : DualPart} {pq : Signs}

/-- The shifted packet bijection from the character and the upper PBW bound. -/
theorem packet_shifted_equiv (B : Family)
    (ht : μ.colLens = glRaw ν.colLens bs)
    (f : Shifted ν bs.sum pq → HCModule S)
    (R : HCModule S → (Orbits (B.Q pq) μ) → ℕ)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ho : ∀ i, Over ψ (f i).M.ann)
    (hs : ∀ i, ∀ z : Z, ∀ v, (f i).action z.val v = χ z • v)
    (hv : ∀ i, D.pbw.variety (f i).M.ann ⊆ D.pbw.variety I)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x)
    (hr : ∀ i x, R (f i) x = if (B.signedOrbits μ pq x).val.val ∈ support (shiftedSigns ν bs.sum pq i).val.val bs then 1 else 0)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (fixedList ν.colLens bs.sum pq).length) :
    ∃ hm : ∀ i, Member I Z χ (f i), ∃ e : Shifted ν bs.sum pq ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  exact unitary_factor_equiv B ht f R (packet_sums f R hc hu ho hs hv hl) hr hp he h

end BMSZ.Counting.Continuation.AV.Packet
