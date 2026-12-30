import CombUnipotent.LeviExtension.PathGraphExistence
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Pointwise path labels assemble by choice -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J D : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : D → B →+* F) (τ : R →+* F)

/-- Pointwise path labels assemble by choice. -/
theorem path_graph_map [Fintype J] {m : ℕ} (hb : power_bound v z m) (hk : ∀ y, v y = 0 → z ^ (m + m) * y ∈ I) (hI : ∀ a, I ≤ RingHom.ker (χ a)) (hz : ∀ a, χ a z ≠ 0) (hg : common_section v g) (ht : ∀ a r, χ a (g r) = τ r) : ∃ p : D → J, ∀ a y, χ a y = τ (v y (p a)) := by
  classical
  have hex : ∀ a : D, ∃ i : J, ∀ y : B, χ a y = τ (v y i) := by
    intro a
    exact (path_graph_existence R B F J v g z I (χ a) τ hb hk (hI a) (hz a) hg (ht a)).exists
  exact ⟨fun a => Classical.choose (hex a), fun a y => Classical.choose_spec (hex a) y⟩

end BMSZ.Theory.LeviExtension.Effective
