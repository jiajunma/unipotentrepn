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

/-- The actual Hermitian coefficient rule is a surjective indicator partition. -/
theorem unitary_partition (B : Family)
    (ht : μ.colLens = glRaw ν.colLens bs)
    (f : Shifted ν bs.sum pq → HCModule S)
    (R : HCModule S → (Orbits (B.Q pq) μ) → ℕ)
    (hr : ∀ i x, R (f i) x = if (B.signedOrbits μ pq x).val.val ∈ support (shiftedSigns ν bs.sum pq i).val.val bs then 1 else 0) :
    ∃ π : Orbits (B.Q pq) μ → Shifted ν bs.sum pq, Function.Surjective π ∧ ∀ i x, R (f i) x = (if π x = i then 1 else 0) := by
  obtain ⟨π, hπ, h⟩ := mixed_orbits ht B pq
  refine ⟨π, hπ, ?_⟩
  intro i x
  rw [hr i x]
  by_cases he : π x = i
  · rw [if_pos ((h x i).mpr he), if_pos he]
  · rw [if_neg (mt (h x i).mp he), if_neg he]

end BMSZ.Counting.Continuation.AV.Packet
