import CombUnipotent.Symmetric.MarkedSimpleOrbit

/-! # Equivalence on simple actions and their continuity tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.FiniteIrrep

theorem intertwiner_detects_character {G : Type} [Group G] (X Y : Action G) (f : X.V →L[ℂ] Y.V)
    (hf : X.Intertwines Y f) (hne : f ≠ 0) (χ ψ : G →* ℂ) (hx : ∀ g v, X.act g v = χ g • v)
    (hy : ∀ g v, Y.act g v = ψ g • v) :
    χ = ψ := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    apply hne
    apply ContinuousLinearMap.ext
    intro w
    by_contra hw
    exact h ⟨w, hw⟩
  apply MonoidHom.ext
  intro g
  apply smul_left_injective ℂ hv
  simpa only [hx g v, hy g (f v), map_smul] using hf g v

theorem intertwines_of_common_scalar {G : Type} [Group G] (X Y : Action G) (χ : G →* ℂ)
    (hx : ∀ g v, X.act g v = χ g • v) (hy : ∀ g v, Y.act g v = χ g • v) (f : X.V →L[ℂ] Y.V) :
    X.Intertwines Y f := by
  intro g v
  rw [hx g v, hy g (f v), map_smul]

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
