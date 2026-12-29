import CombUnipotent.CountingProof.MetaplecticAction
import CombUnipotent.CountingProof.ReplaceClassical

/-! # The metaplectic row of (6.19) and the product in (6.23)

Both factors carry the double cover. In this row the bad standard
space already has the required split form and dimension. Relevance
follows from the ambient dimension and the dual orbit hypotheses.
The conclusion allows either block to be empty.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard BMSZ.Analysis Module DualPart

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {xs : DualPart}

theorem symplectic_split (n : ℕ) : (symplecticSpace n).toFormSpace.Split := by
  rw [FormSpace.split_iff, symplectic_indices]
  exact ⟨rfl, fun h ↦ by cases h⟩

theorem metaplectic_ranks (Y : ClassicalData .M W) (h : DualOrbit xs (BMSZ.Counting.root .M))
    (hd : finrank ℂ W = orbitDim xs (BMSZ.Counting.root .M)) :
    let m := nb xs .M
    let z := reduced xs .M (Y.form.indices ⊤)
    Fits xs .M (Y.form.indices ⊤) ∧
      (z.1, z.1) = z ∧
      2*z.1 = orbitDim (good xs .M) (BMSZ.Counting.root .M) ∧
      finrank ℂ W = 2*(m+z.1) := by
  have hz : Form xs .M (Y.form.indices ⊤) := ⟨Y.dimension.trans hd, Y.allowed⟩
  have hf := fits_balanced h hz rfl
  have hg := reduced_form h hz hf
  let z := reduced xs .M (Y.form.indices ⊤)
  have he : z.1 = z.2 := hg.allowed
  have he' : 2*z.1 = orbitDim (good xs .M) (BMSZ.Counting.root .M) :=
    (two_mul _).trans ((congrArg (z.1 + ·) he).trans hg.dimension)
  refine ⟨hf, Prod.ext rfl he, he', ?_⟩
  change finrank ℂ W = 2*(nb xs .M + z.1)
  rw [hd, h.dimension_split, mul_add, he', add_comm]
  rfl

theorem metaplectic_6_19 (Y : ClassicalData .M W) (h : DualOrbit xs (BMSZ.Counting.root .M))
    (hd : finrank ℂ W = orbitDim xs (BMSZ.Counting.root .M)) :
    let m := nb xs .M
    let z := reduced xs .M (Y.form.indices ⊤)
    let n := z.1
    Fits xs .M (Y.form.indices ⊤) ∧
      (symplecticSpace m).toFormSpace.Split ∧
      (symplecticSpace m).form.indices ⊤ = badIndices .M m ∧
      (symplecticSpace n).form.indices ⊤ = z ∧
      finrank ℂ (V (balanced n)) = orbitDim (good xs .M) (BMSZ.Counting.root .M) ∧
      ∃ e : V (balanced (m+n)) ≃ₗ[ℂ] W, ∃ he : (symplecticSpace (m+n)).Preserves Y e,
        ((symplecticSpace m).product (symplecticSpace n) (balanced_even m)).Preserves Y
          (productCoordinates e) ∧
        (∀ x : Mp m × Mp n, original e (mpSum m n x) =
          (blockHom _ (ClassicalData.blocks (product_preserves he))
            (standardProjection m x.1, standardProjection n x.2)).val) ∧
        (mpSum m n).range = (sympSum m n).range.comap (project (symp (m+n))) ∧
        (∀ x, mpSum m n x = 1 ↔ x = 1 ∨ x = (centralSign (symp m), centralSign (symp n))) ∧
        IsCoveringMap (mpSum m n).rangeRestrict := by
  obtain ⟨hf, hz, hn, hw⟩ := metaplectic_ranks Y h hd
  obtain ⟨e, he⟩ := (symplectic_coordinates Y _).mpr hw
  exact ⟨hf, symplectic_split _, symplectic_indices _, (symplectic_indices _).trans hz,
    (balanced_dim _).trans hn, e, he, product_preserves he, merge_action he,
    merge_range_eq _ _, merge_kernel, merge_covering _ _⟩

end BMSZ.Counting.Metaplectic
