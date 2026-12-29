import CombUnipotent.CountingProof.StringSummands

/-! # The row support of each parity sum

Projection to each row gives an exact support test. The sum of
the two spaces is direct and exhausts the actual representation.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open LinearMap BMSZ.Orbit
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : Triple V} {xs : DualPart} {u : V ≃ₗ[ℂ] Strings xs}

theorem sum_stable (A : Triple V) (p : ℕ) : Stable A (paritySum A p) := by
  have hmap (L : Module.End ℂ V)
      (h : ∀ U : Submodule ℂ V, Simple A U → ∀ x ∈ U, L x ∈ U) :
      paritySum A p ≤ (paritySum A p).comap L := by
    refine iSup_le fun U ↦ iSup_le fun hs ↦ iSup_le fun hp ↦ ?_
    intro x hx
    exact (le_iSup_of_le U (le_iSup_of_le hs (le_iSup_of_le hp le_rfl)) :
      U ≤ paritySum A p) (h U hs x hx)
  exact ⟨fun _ hx ↦ hmap A.E (fun _ hs ↦ hs.raise) hx,
    fun _ hx ↦ hmap A.F (fun _ hs ↦ hs.lower) hx⟩

theorem parity_support (h : Intertwines A (strings xs) u.toLinearMap)
    {p : ℕ} {x : V} (hx : x ∈ paritySum A p) {j : Fin xs.length} (hj : xs.get j % 2 ≠ p) :
    u x j = 0 := by
  have hk : paritySum A p ≤ ker (rowProjection u j) := by
    refine iSup_le fun U ↦ iSup_le fun hs ↦ iSup_le fun hp ↦ ?_
    intro y hy
    apply mem_ker.mpr
    change u y j = 0
    by_contra hz
    exact hj ((congrArg (· % 2) (simple_projection A u h hs hy j hz)).symm.trans hp)
  exact mem_ker.mp (hk hx)

theorem parity_mem_iff (h : Intertwines A (strings xs) u.toLinearMap)
    (hp : ∀ d ∈ xs, 0 < d) (p : ℕ) (x : V) :
    x ∈ paritySum A p ↔ ∀ j : Fin xs.length, xs.get j % 2 ≠ p → u x j = 0 := by
  refine ⟨fun hx _ hj ↦ parity_support h hx hj, fun hx ↦ ?_⟩
  rw [← sum_rowInclusion u x]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : xs.get j % 2 = p
  · rw [← hj]
    exact rowInclusion_mem A u h j (hp _ (List.get_mem _ j)) _
  · rw [hx j hj, map_zero]
    exact Submodule.zero_mem _

theorem parity_split (h : Intertwines A (strings xs) u.toLinearMap)
    (hp : ∀ d ∈ xs, 0 < d) (p : ℕ) (hb : p < 2) :
    IsCompl (paritySum A p) (paritySum A (1-p)) := by
  constructor
  · refine disjoint_iff.mpr (bot_unique ?_)
    rintro x ⟨hx, hy⟩
    rw [Submodule.mem_bot]
    apply u.injective
    rw [map_zero]
    funext j
    by_cases hj : xs.get j % 2 = p
    · exact parity_support h hy (j := j) (by omega)
    · exact parity_support h hx hj
  · refine codisjoint_iff.mpr (top_unique ?_)
    intro x _
    rw [← sum_rowInclusion u x]
    apply Submodule.sum_mem
    intro j _
    have hx := rowInclusion_mem A u h j (hp _ (List.get_mem _ j)) (u x j)
    by_cases hj : xs.get j % 2 = p
    · rw [hj] at hx
      exact Submodule.mem_sup_left hx
    · rw [show xs.get j % 2 = 1-p by omega] at hx
      exact Submodule.mem_sup_right hx

end BMSZ.Counting.Neutral
