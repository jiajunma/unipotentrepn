import CombUnipotent.AC.ReesKernel
import Mathlib.RingTheory.Support

/-! # The special fibre has exactly the expected support by Nakayama
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical Pointwise

variable {B X Y : Type} [CommRing B] [AddCommGroup X] [Module B X]
    [AddCommGroup Y] [Module B Y]

theorem special_support [Module.Finite B X] (t : B) (q : X →ₗ[B] Y)
    (hq : Function.Surjective q) (hk : ∀ x, q x = 0 ↔ ∃ z, t • z = x)
    (p : PrimeSpectrum B) :
    Module.annihilator B Y ≤ p.asIdeal ↔ Module.annihilator B X ≤ p.asIdeal ∧ t ∈ p.asIdeal := by
  let U := t • (⊤ : Submodule B X)
  have hi (x : X) : U.mkQ x = 0 ↔ q x = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,hk]
    exact ⟨fun ⟨z,_,e⟩ ↦ ⟨z,e⟩,fun ⟨z,e⟩ ↦ ⟨z,Submodule.mem_top,e⟩⟩
  obtain ⟨e⟩ := quotient_iso U.mkQ q U.mkQ_surjective hq hi
  haveI := Module.Finite.of_surjective q hq
  have e' : Module.support B (QuotSMulTop t X) = Module.support B Y := e.support_eq
  rw [← Module.mem_support_iff_of_finite,← Module.mem_support_iff_of_finite,
    ← e',Module.support_quotSMulTop,Set.mem_inter_iff]
  exact and_congr_right fun _ ↦ Set.singleton_subset_iff

end BMSZ.AC.Rees
