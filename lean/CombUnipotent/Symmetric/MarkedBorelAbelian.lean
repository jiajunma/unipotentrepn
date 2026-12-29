import CombUnipotent.Symmetric.MarkedBorelProjection

/-! # The abelianization of a Borel and the map in Counting (4.1) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : Equiv.Perm (Fin n))

def column (f : triangular B a) (j : Fin n) : triangular B a :=
  ⟨f.val * proj B j, Above.mul (r := 0) (s := 0) f.property (diagonal_le B a (proj_mem B j))⟩

theorem columns_sum (f : triangular B a) : ∑ j, column B a f j = f := by
  apply (show Function.Injective (triangular B a).incl from Subtype.val_injective)
  rw [map_sum]
  change ∑ j, f.val * proj B j = f.val
  rw [← Finset.mul_sum]
  have h : ∑ j, proj B j = 1 := by
    ext v
    rw [LinearMap.sum_apply]
    exact B.sum_repr v
  rw [h, mul_one]

theorem bracket_column (f : triangular B a) (j : Fin n) (h : entry B f.val j j = 0) :
    ⁅column B a f j, (⟨proj B j, diagonal_le B a (proj_mem B j)⟩ : triangular B a)⁆ =
      column B a f j := by
  apply Subtype.ext
  change ⁅f.val * proj B j, proj B j⁆ = f.val * proj B j
  rw [Ring.lie_def, mul_assoc, proj_mul, ← mul_assoc, extract_entry, h, zero_smul, sub_zero]

abbrev derived : Submodule K (triangular B a) :=
  (derivedSeries K (triangular B a) 1).toSubmodule

theorem derived_eq_span : derived B a =
    Submodule.span K {⁅x, y⁆ | (x : triangular B a) (y : triangular B a)} :=
  coe_derivedSeries_one_eq K (triangular B a)

theorem ker_projection : LinearMap.ker (projection B a) = derived B a := by
  rw [derived_eq_span]
  apply le_antisymm
  · intro f hf
    have he := (projection_zero_iff B a f).mp (LinearMap.mem_ker.mp hf)
    rw [← columns_sum B a f]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.subset_span ⟨_, _, bracket_column B a f j (he j)⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact LinearMap.mem_ker.mpr (projection_bracket B a x y)

def abelianization : (triangular B a ⧸ derived B a) ≃ₗ[K] diagonalLie B :=
  (Submodule.quotEquivOfEq _ _ (ker_projection B a).symm).trans
    ((projection B a).quotKerEquivOfSurjective (projection_onto B a))

theorem abelianization_mk (f : triangular B a) :
    abelianization B a (Submodule.Quotient.mk f) = projection B a f := rfl

theorem abelianization_symm (d : diagonalLie B) :
    (abelianization B a).symm d =
      Submodule.Quotient.mk (LieSubalgebra.inclusion (diagonal_le B a) d) :=
  (abelianization B a).symm_apply_eq.mpr (projection_fixes B a d).symm

end BMSZ.Counting.Symmetric.Marked.Cartan
