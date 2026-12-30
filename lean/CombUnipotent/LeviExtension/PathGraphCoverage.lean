import CombUnipotent.LeviExtension.PathGraphMap
import CombUnipotent.LeviExtension.PathGraphEquiv
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # A label assignment yields the required equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J D : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : D → B →+* F) (τ : R →+* F)

/-- A label assignment yields the required equivalence. -/
theorem path_graph_coverage [Fintype D] [Fintype J] {m : ℕ}
    (hb : power_bound v z m)
    (hk : ∀ y, v y = 0 → z ^ (m + m) * y ∈ I)
    (hI : ∀ a, I ≤ RingHom.ker (χ a))
    (hz : ∀ a, χ a z ≠ 0)
    (hg : common_section v g)
    (ht : ∀ a r, χ a (g r) = τ r)
    (hi : Function.Injective χ)
    (hcard : Fintype.card D = Fintype.card J) :
    ∃ e : D ≃ J, ∀ a y, χ a y = τ (v y (e a)) := by
  obtain ⟨p, hp⟩ := path_graph_map v g z I χ τ hb hk hI hz hg ht
  exact path_graph_equiv v χ τ hi hcard p hp

end BMSZ.Theory.LeviExtension.Effective
