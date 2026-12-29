import CombUnipotent.Theory.JAMSFixedGreatest
import CombUnipotent.Theory.JAMSStableAction

/-! # The stable part of the original annihilator in the full group test -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem stable_annihilator_iff {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List
    ℤ} (hk : f.kernel n l = fixedKernel χ) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (d : f.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ IsGreatest {I | OverFixed χ I} (stablePart (Annihilator.ideal d)) := by
  obtain ⟨M, hM⟩ := fixed_greatest χ
  have he : {I : TwoSidedIdeal (f.U n) | Over l I} = {I | OverFixed χ I} := by
    apply Set.ext
    intro I
    exact over_fixed_iff χ hk I
  have hg : IsGreatest {I | Over l I} M := by
    rw [he]
    exact hM
  rw [killed_iff_stablePart hg d]
  constructor
  · intro h
    rw [h]
    exact hM
  · intro h
    exact le_antisymm (hM.2 h.1) (h.2 hM.1)

theorem stable_annihilator_eq {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List ℤ}
    (hv : f.verma n l ≠ ⊤) (hχ : onGenerator (f.verma n l) χ) {M : TwoSidedIdeal (f.U n)} (hm :
    IsGreatest {I | OverFixed χ I} M) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (d :
    f.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ stablePart (Annihilator.ideal d) = M := by
  have hk := kernel_eq_fixedKernel χ hv hχ
  have hset : {I : TwoSidedIdeal (f.U n) | Over l I} =
      {I : TwoSidedIdeal (f.U n) | OverFixed χ I} := by
    ext I
    exact over_fixed_iff χ hk I
  have hm' : IsGreatest {I : TwoSidedIdeal (f.U n) | Over l I} M := by
    rw [hset]
    exact hm
  exact killed_iff_stablePart hm' d

theorem fixed_unique_maximal {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) (I :
    TwoSidedIdeal (f.U n)) :
    Maximal (OverFixed χ) I ↔ IsGreatest {J | OverFixed χ J} I := by
  obtain ⟨M, hm⟩ := fixed_greatest χ
  constructor
  · intro hi
    have hIM : I ≤ M := hm.2 hi.1
    have hMI : M ≤ I := hi.2 hm.1 hIM
    have hEq : I = M := le_antisymm hIM hMI
    rw [hEq]
    exact hm
  · intro h
    exact ⟨h.1, fun _ hj _ => h.2 hj⟩

end BMSZ.Theory.Paper.JAMS.Family
