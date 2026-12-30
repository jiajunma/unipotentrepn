import CombUnipotent.LeviExtension.PathProductVanish
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Graph-kernel witnesses cannot all avoid the character kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- Graph-kernel witnesses cannot all avoid the character kernel. -/
theorem path_product_detect [Fintype J] (h : RingHom.ker v ≤ RingHom.ker χ) : ∃ i : J, graph_kernel v i ≤ RingHom.ker χ := by
  classical
  by_contra hneg
  have hnot : ∀ i : J, ¬ graph_kernel v i ≤ RingHom.ker χ := by
    intro i hi
    exact hneg ⟨i, hi⟩
  have hex : ∀ i : J, ∃ a : B, a ∈ graph_kernel v i ∧ a ∉ RingHom.ker χ := by
    intro i
    by_contra hn
    apply hnot i
    intro x hx
    by_contra hxk
    exact hn ⟨x, hx, hxk⟩
  choose a ha_mem ha_not using hex
  have hva : ∀ i : J, v (a i) i = 0 := by
    intro i
    exact (graph_kernel_mem (f := v)).mp (ha_mem i)
  let b : B := ∏ i : J, a i
  have hvb : v b = 0 := by
    dsimp [b]
    exact path_product_vanish v a hva
  have hbker : b ∈ RingHom.ker v := by
    simpa using hvb
  have hbχ : b ∈ RingHom.ker χ := h hbker
  have hχb : χ b = 0 := by
    simpa using hbχ
  have hχprod : χ b = ∏ i : J, χ (a i) := by
    simp [b]
  have hprod : (∏ i : J, χ (a i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    intro hzero
    exact ha_not i (by simpa using hzero)
  have hprod0 : (∏ i : J, χ (a i)) = 0 := by
    rw [← hχprod]
    exact hχb
  exact hprod hprod0

end BMSZ.Theory.LeviExtension.Effective
