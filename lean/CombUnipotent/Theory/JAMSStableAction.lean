import CombUnipotent.Theory.JAMSStableTests
import CombUnipotent.Theory.JAMSInvariantKernel
import CombUnipotent.Theory.JAMSCharacterTransport
import CombUnipotent.Theory.PrimitiveKernel

/-! # The stable annihilator on the original nonzero space and the cyclic kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem kernel_eq_fixedKernel {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List ℤ}
    (hi : f.verma n l ≠ ⊤) (hχ : onGenerator (f.verma n l) χ) :
    f.kernel n l = fixedKernel χ := by
  apply Set.ext
  intro u
  constructor
  · intro hu
    obtain ⟨hu_inv, hu_rel⟩ := (kernel_iff_fixed l u).mp hu
    let z : Subalgebra.center ℂ (f.U n) := ⟨u, fixed_central hu_inv⟩
    refine ⟨z, rfl, hu_inv, ?_⟩
    exact (onGenerator_zero hi hχ z).mp hu_rel
  · rintro ⟨z, rfl, hz, h0⟩
    exact (kernel_iff_fixed l z.val).mpr
      ⟨hz, (onGenerator_zero hi hχ z).mpr h0⟩

theorem stablePart_vectors {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) (x : f.U n) :
    x ∈ stablePart (Annihilator.ideal d) ↔ ∀ g : f.fullGroup n, ∀ v, d (f.fullAction n g x) v =
      0 := by
  rw [mem_stablePart]
  simp only [Annihilator.mem]

theorem killed_iff_stablePart {f : Family} {n : ℕ} {l : List ℤ} {M : TwoSidedIdeal (f.U n)} (hm :
    IsGreatest {I | Over l I} M) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (d : f.U n
    →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ stablePart (Annihilator.ideal d) = M := by
  constructor
  · rintro ⟨I, hi, h⟩
    have hMI : M ≤ I := hi.2 hm.1 (hm.2 hi.1)
    have hMA : M ≤ Annihilator.ideal d := by
      intro a ha
      exact Annihilator.mem.mpr (h a (hMI ha))
    obtain ⟨_, hker, hs⟩ := (over_iff_full l M).mp hm.1
    have hMstable : M ≤ stablePart (Annihilator.ideal d) :=
      le_stablePart hs hMA
    have hSM : stablePart (Annihilator.ideal d) ≤ M := by
      apply hm.2
      apply (over_iff_full l (stablePart (Annihilator.ideal d))).mpr
      refine ⟨?_, ?_, stablePart_stable (Annihilator.ideal d)⟩
      · intro heq
        apply Annihilator.proper d
        apply top_unique
        rw [← heq]
        exact stablePart_le (Annihilator.ideal d)
      · intro a ha
        exact hMstable (hker ha)
    exact le_antisymm hSM hMstable
  · intro hEq
    refine ⟨M, ⟨hm.1, fun _ hj _ => hm.2 hj⟩, ?_⟩
    intro a ha
    rw [← hEq] at ha
    exact Annihilator.mem.mp (stablePart_le (Annihilator.ideal d) ha)

end BMSZ.Theory.Paper.JAMS.Family
