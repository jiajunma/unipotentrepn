import CombUnipotent.LeviExtension.PathSectionGraph
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # The two path formulas force the same branch index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- The two path formulas force the same branch index. -/
theorem path_graph_unique {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (χ : B →+* F) (τ : R →+* F)
    {m : ℕ} (hb : power_bound v z m) (hg : common_section v g)
    (ht : ∀ r, χ (g r) = τ r) (hz : χ z ≠ 0)
    {i j : J} (hi : ∀ y, χ y = τ (v y i))
    (hj : ∀ y, χ y = τ (v y j)) : i = j := by
  have hp : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hs : z ∉ RingHom.ker χ := by
    intro h
    apply hz
    simpa using h
  have hiK : graph_kernel v i ≤ RingHom.ker χ :=
    (path_section_graph v g χ τ hg ht i).mpr hi
  have hjK : graph_kernel v j ≤ RingHom.ker χ :=
    (path_section_graph v g χ τ hg ht j).mpr hj
  exact graph_kernel_unique (v := v) (p := RingHom.ker χ) hb hp hs hiK hjK

end BMSZ.Theory.LeviExtension.Effective
