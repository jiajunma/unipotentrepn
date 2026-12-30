import CombUnipotent.LeviExtension.PathPowerKernel
import CombUnipotent.LeviExtension.PathProductDetect
import CombUnipotent.LeviExtension.PathSectionGraph
import CombUnipotent.LeviExtension.PathGraphUnique
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # A component kernel is contained in the character kernel, giving the unique graph formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- A component kernel is contained in the character kernel, giving the unique graph formula. -/
theorem path_graph_existence (R B F J : Type) [CommRing R] [CommRing B] [Field F] (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B) (χ : B →+* F) (τ : R →+* F) [Fintype J] {m : ℕ} (hb : power_bound v z m) (hk : ∀ (y : B), v y = 0 → z ^ (m + m) * y ∈ I) (hI : I ≤ RingHom.ker χ) (hz : χ z ≠ 0) (hg : ∀ (r : R) (i : J), v (g r) i = r) (ht : ∀ (r : R), χ (g r) = τ r) : ∃! i : J, ∀ (y : B), χ y = τ (v y i) := by
  have hker : RingHom.ker v ≤ RingHom.ker χ :=
    path_power_kernel v z I χ hk hI hz
  obtain ⟨i₀, hi₀⟩ := path_product_detect v χ hker
  have hgraph : ∀ y : B, χ y = τ (v y i₀) :=
    (path_section_graph v g χ τ hg ht i₀).mp hi₀
  refine ⟨i₀, hgraph, ?_⟩
  intro j hj
  exact (path_graph_unique v g z χ τ hb hg ht hz hgraph hj).symm

end BMSZ.Theory.LeviExtension.Effective
