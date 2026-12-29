import CombUnipotent.Analysis.ThetaSaturation
import CombUnipotent.Analysis.ThetaCompactAction

/-! # Invariant operators act inside a finite compact saturation
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

theorem bounded_powers {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    (r : G →* Module.End ℂ X) (ht : FiniteTypes r) (x : X)
    [FiniteDimensional ℂ (orbit r x)]
    (T : Module.End ℂ X) (hc : ∀ k, Commute T (r k)) :
  ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧ ∀ n : ℕ, (T^n) x ∈ S := by
  obtain ⟨S, hfin, hle, hstable⟩ := ht.saturate (orbit r x) (orbit_stable r x)
  refine ⟨S, hfin, fun n => ?_⟩
  exact hstable (T ^ n) (fun k => (hc k).pow_left n) x (hle (self_mem_orbit r x))

end BMSZ.AC.Rees
