import CombUnipotent.CountingProof.SymplecticBlocks

/-! # The canonical product of the standard alternating spaces

The inverse permutation on signed coordinates preserves the
alternating form and the real structure. On the two isometry
groups this gives the ordinary product action of (6.23).
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard Module

variable {m n : ℕ}

theorem balanced_dim (n : ℕ) : finrank ℂ (V (balanced n)) = 2*n :=
  (symplectic_coordinates (symplecticSpace n) n).mp
    ⟨LinearEquiv.refl ℂ _, fun _ _ ↦ rfl, fun _ ↦ rfl, fun h ↦ by cases h⟩

theorem balanced_even (n : ℕ) : Even (finrank ℂ (V (balanced n))) :=
  (balanced_dim n).symm ▸ even_two_mul n

theorem cut_hermitian (m n : ℕ) (x y : V (balanced (m+n))) :
    Q (balanced (m+n)) x y =
      Q (balanced m) (cut m n x).1 (cut m n y).1 +
      Q (balanced n) (cut m n x).2 (cut m n y).2 :=
  split_form (cv := false) (b := balanced m) (g := balanced n) x y

theorem cut_alternating (m n : ℕ) (x y : V (balanced (m+n))) :
    alternating (m+n) x y =
      alternating m (cut m n x).1 (cut m n y).1 +
      alternating n (cut m n x).2 (cut m n y).2 := by
  rw [alternating_apply, cut_hermitian m n, cut_exchange, mul_add]
  rfl

theorem symp_product (m n : ℕ) :
    ((symplecticSpace m).product (symplecticSpace n) (balanced_even m)).Preserves
      (symplecticSpace (m+n)) (cut m n).symm := by
  refine ⟨?_, ?_, fun h ↦ by cases h⟩
  · intro x y
    have h := cut_alternating m n ((cut m n).symm x) ((cut m n).symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h
  · intro x
    apply (cut m n).injective
    change cut m n (exchange (m+n) ((cut m n).symm x)) = _
    rw [cut_exchange, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl

theorem sympSum_apply (g : symp m) (h : symp n) (u : V (balanced m)) (v : V (balanced n)) :
    (sympEquiv _ (sympSum m n (g, h))).val ((cut m n).symm (u, v)) =
      (cut m n).symm ((sympEquiv m g).val u, (sympEquiv n h).val v) := by
  apply (cut m n).injective
  rw [LinearEquiv.apply_symm_apply, symp_apply, sympSum_val, cut_action,
    LinearEquiv.apply_symm_apply]
  rfl

theorem symp_block_equiv (g : symp m) (h : symp n) :
    sympEquiv _ (sympSum m n (g, h)) =
      blockHom _ (ClassicalData.blocks (symp_product m n)) (sympEquiv m g, sympEquiv n h) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨⟨u, v⟩, rfl⟩ := (cut m n).symm.surjective x
  exact (sympSum_apply g h u v).trans
    (blockHom_apply (ClassicalData.blocks (symp_product m n)) _ _ u v).symm

end BMSZ.Counting.Metaplectic
