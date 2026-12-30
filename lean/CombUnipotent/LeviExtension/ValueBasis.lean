import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! # A finite basis chosen among the values -/

namespace BMSZ.Theory.LeviExtension.Effective
open Module Submodule

/-- Choose evaluation points and extend the dual coordinates of their
values to the ambient vector space. The index set can be empty. -/
theorem value_basis {G U : Type} {𝕜 : Type} [Field 𝕜] [AddCommGroup U] [Module 𝕜 U]
    (x : G → U) [FiniteDimensional 𝕜 (span 𝕜 (Set.range x))] :
    ∃ (n : ℕ) (a : Fin n → G) (l : Fin n → U →ₗ[𝕜] 𝕜),
      ∀ g, x g = ∑ i, l i (x g) • x (a i) := by
  classical
  let W := span 𝕜 (Set.range x)
  have hx (g : G) : x g ∈ W := subset_span (Set.mem_range_self g)
  let y : G → W := fun g ↦ ⟨x g, hx g⟩
  have hy : ⊤ ≤ span 𝕜 (Set.range y) :=
    ((span_range_subtype_eq_top_iff W hx).mpr rfl).ge
  let b := Basis.ofSpan hy
  let e := b.indexEquiv (finBasis 𝕜 W)
  let c := b.reindex e
  have hc (i : Fin (finrank 𝕜 W)) : c i ∈ Set.range y := by
    rw [show c i = b (e.symm i) from b.reindex_apply e i]
    exact Basis.ofSpan_subset hy (Set.mem_range_self _)
  choose a ha using hc
  choose l hl using fun i ↦ (c.coord i).exists_extend (p := W)
  refine ⟨_, a, l, fun g ↦ ?_⟩
  have h := congrArg W.subtype (c.sum_repr (y g))
  rw [map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hi : l i (x g) = c.repr (y g) i :=
    DFunLike.congr_fun (hl i) (y g)
  rw [map_smul, hi, ← ha i]
  rfl

end BMSZ.Theory.LeviExtension.Effective
