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

end BMSZ.Theory.Paper.JAMS.Family
