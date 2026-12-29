import CombUnipotent.Theory.JAMSFixedLifts

/-! # Properness of sums over one restricted character -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem fixed_sup_proper {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {I J :
    TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) (hj : OverFixed χ J) :
    I ⊔ J ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx, y, hy, he⟩ :=
    TwoSidedIdeal.mem_sup.mp ((I ⊔ J).one_mem_iff.mpr htop)
  obtain ⟨z, hz, hxz⟩ := fixed_decomposition χ hi hj hx hy he
  have hzI : z ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem hx hxz.1
  have hzJ : z ∈ J := fixed_transfer χ hi hj hz hzI
  have hxJ : x ∈ J := by
    simpa only [sub_add_cancel] using J.add_mem hxz.2 hzJ
  apply hj.1
  apply J.one_mem_iff.mp
  rw [← he]
  exact J.add_mem hxJ hy

end BMSZ.Theory.Paper.JAMS.Family
