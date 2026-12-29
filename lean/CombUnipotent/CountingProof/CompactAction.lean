import CombUnipotent.CountingProof.CompactMatrix

/-! # The compact embedding and its determinant

On a compact element the original positive frame is changed only by
a right action of its positive block. This makes the multiplier one
whenever the second argument is compact.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {n : ℕ}

theorem symp_ext {x y : symp n} (e : projection _ x.val = projection _ y.val) : x = y :=
  Subtype.ext (plain_injective rfl e)

def compactAction (n : ℕ) : CompactMatrix n →* symp n where
  toFun A := Classical.choose (compact_exists A)
  map_one' := by
    apply symp_ext
    rw [Classical.choose_spec (compact_exists _), compactMatrix_one, Subgroup.coe_one, map_one]
  map_mul' A B := by
    apply symp_ext
    rw [Classical.choose_spec (compact_exists _), compactMatrix_mul, Subgroup.coe_mul, map_mul,
      Classical.choose_spec (compact_exists _), Classical.choose_spec (compact_exists _)]

theorem compact_matrix (A : CompactMatrix n) :
    projection _ (compactAction n A).val = compactMatrix A := Classical.choose_spec (compact_exists A)

theorem compact_injective (n : ℕ) : Function.Injective (compactAction n) := by
  intro A B h
  have e := congrArg (fun g : symp n ↦ projection _ g.val) h
  change projection _ (compactAction n A).val = projection _ (compactAction n B).val at e
  rw [compact_matrix, compact_matrix] at e
  apply Subtype.ext
  ext i j
  exact congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) e

theorem compact_cont (n : ℕ) : Continuous (compactAction n) := by
  apply into_symp
  simp only [compact_matrix]
  exact compactMatrix_cont n

theorem compact_embedding (n : ℕ) : Topology.IsClosedEmbedding (compactAction n) :=
  (compact_cont n).isClosedEmbedding (compact_injective n)

theorem compact_image (n : ℕ) : IsCompact ((compactAction n).range : Set (symp n)) :=
  isCompact_range (compact_cont n)

theorem compact_move (A : CompactMatrix n) :
    move (compactAction n A).val (origin _) = reframe (origin _) (Unitary.toUnits A) := by
  apply Subtype.ext
  change projection _ (compactAction n A).val * pad (1 : Square (balanced n)) = pad 1 * A.val
  rw [compact_matrix, pad_mul, one_mul]
  ext i j
  have hp (X : Square (balanced n)) (i j : Fin n) : pad X (Sum.inl i) j = X i j := rfl
  have hn (X : Square (balanced n)) (i j : Fin n) : pad X (Sum.inr i) j = 0 := rfl
  cases i <;> simp [compactMatrix, hp, hn, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem compact_base (A : CompactMatrix n) :
    base (compactAction n A).val = A.val.det := by
  rw [base, factor, compact_move, weight_reframe, weight_origin, one_mul, div_one]
  rfl

theorem compact_multiplier (g : group (balanced n)) (A : CompactMatrix n) :
    multiplier g (compactAction n A).val = 1 := by
  rw [multiplier, compact_move, root_change, root_origin]

end BMSZ.Counting.Metaplectic
