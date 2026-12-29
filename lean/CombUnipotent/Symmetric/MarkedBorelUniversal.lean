import CombUnipotent.Symmetric.MarkedBorelAbelian

/-! # The canonical projection for any Borel containing the diagonal -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : Equiv.Perm (Fin n))

theorem projection_unique (p : triangular B a →ₗ[K] diagonalLie B)
    (hf : ∀ d, p (LieSubalgebra.inclusion (diagonal_le B a) d) = d)
    (hb : ∀ f g : triangular B a, p ⁅f, g⁆ = 0) : p = projection B a := by
  have hk : LinearMap.ker (projection B a) ≤ LinearMap.ker p := by
    rw [ker_projection, derived_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact LinearMap.mem_ker.mpr (hb x y)
  apply LinearMap.ext
  intro f
  have he := hk (show f - LieSubalgebra.inclusion (diagonal_le B a) (projection B a f) ∈
      LinearMap.ker (projection B a) by
    rw [LinearMap.mem_ker, map_sub, projection_fixes, sub_self])
  rwa [LinearMap.mem_ker, map_sub, hf, sub_eq_zero] at he

theorem canonical_projection [CharZero K] (H : LieSubalgebra K (End K V))
    (hd : diagonalLie B ≤ H) (h : IsBorel H) :
    ∃! p : H →ₗ[K] diagonalLie B, (∀ d, p (LieSubalgebra.inclusion hd d) = d) ∧
      (∀ f g : H, p ⁅f, g⁆ = 0) ∧ LinearMap.ker p = (derivedSeries K H 1).toSubmodule := by
  obtain ⟨b, rfl, _⟩ := (borel_iff B H).mp ⟨hd, h⟩
  exact ⟨projection B b, ⟨projection_fixes B b, projection_bracket B b, ker_projection B b⟩,
    fun p hp ↦ projection_unique B b p hp.1 hp.2.1⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
