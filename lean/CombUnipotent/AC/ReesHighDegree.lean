import CombUnipotent.AC.ReesSeparatedCut
import CombUnipotent.AC.ReesFiniteOrbit
import CombUnipotent.AC.ReesPowerSpan

/-! # A commuting operator raising a separated filtration is locally nilpotent
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    (r : G →* End ℂ X) (ht : FiniteTypes r)
    (hl : ∀ x : X, ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ ∀ g, r g x ∈ U)

include ht hl in
theorem locally_nil (F : ℕ → Submodule ℂ X) (hd : Antitone F)
    (hs : ∀ x : X, (∀ n, x ∈ F n) → x = 0)
    (T : End ℂ X) (hc : ∀ g, Commute T (r g))
    (hp : ∀ n : ℕ, ∀ x : X, (T ^ n) x ∈ F n) (x : X) :
    ∃ n : ℕ, (T ^ n) x = 0 := by
  have := orbit_finite r x (hl x)
  obtain ⟨S,hS,hh⟩ := bounded_powers r ht x T hc
  obtain ⟨n,hn⟩ := finite_cut F hd hs S
  exact ⟨n,hn _ (hh n) (hp n x)⟩

end BMSZ.AC.Rees
