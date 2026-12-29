import CombUnipotent.Theory.JAMSClassicalKernel

/-! # The full stable ideal and its scalar action at the computed classical character -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical
open BMSZ BMSZ.Theory

theorem classical_annihilator_iff {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (d : f.U n →ₐ[ℂ]
    Module.End ℂ V) :
    Killed l d ↔ IsGreatest {I | OverFixed (classicalChar f n l) I} (stablePart
      (Annihilator.ideal d)) := by
  exact stable_annihilator_iff (classicalChar f n l) (classical_kernel_character hc hl) d

theorem classical_greatest {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) :
    ∃ M : TwoSidedIdeal (f.U n), IsGreatest {I | Over l I} M ∧ IsGreatest {I | OverFixed
      (classicalChar f n l) I} M := by
  obtain ⟨M, hM⟩ := fixed_greatest (classicalChar f n l)
  have hset : {I : TwoSidedIdeal (f.U n) | Over l I} =
      {I : TwoSidedIdeal (f.U n) | OverFixed (classicalChar f n l) I} := by
    apply Set.ext
    intro I
    exact over_fixed_iff (classicalChar f n l) (classical_kernel_character hc hl) I
  refine ⟨M, ?_, hM⟩
  rw [hset]
  exact hM

theorem fixed_character_action {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {V : Type}
    [AddCommGroup V] [Module ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) (h : OverFixed χ (stablePart
    (Annihilator.ideal d))) (z : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n) :
    d z.val = algebraMap ℂ (Module.End ℂ V) (χ z) := by
  let t : Subalgebra.center ℂ (f.U n) :=
    z - algebraMap ℂ (Subalgebra.center ℂ (f.U n)) (χ z)
  have htχ : χ t = 0 := by
    dsimp only [t]
    rw [map_sub, χ.commutes]
    exact sub_self _
  have htf : t.val ∈ f.invariants n :=
    (f.invariants n).sub_mem hz ((f.invariants n).algebraMap_mem (χ z))
  have hmem : t.val ∈ stablePart (Annihilator.ideal d) :=
    h.2.1 ⟨t, rfl, htf, htχ⟩
  have hann : t.val ∈ Annihilator.ideal d :=
    stablePart_le (Annihilator.ideal d) hmem
  unfold Annihilator.ideal at hann
  rw [TwoSidedIdeal.mem_ker] at hann
  change d (z.val - algebraMap ℂ (f.U n) (χ z)) = 0 at hann
  rw [map_sub, d.commutes] at hann
  exact sub_eq_zero.mp hann

end BMSZ.Theory.Paper.JAMS.Family
