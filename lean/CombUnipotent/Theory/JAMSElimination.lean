import CombUnipotent.Theory.JAMSColumnShear
import CombUnipotent.Theory.JAMSColumnShearProofs
import CombUnipotent.Theory.JAMSColumnShearIdentities

/-! # Reduction to a diagonal matrix without a commutative determinant -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Elimination

open Matrix

/-- The inverse is obtained by changing the sign of the nilpotent term. -/
def unipotent {A : Type} [Ring A] (x : A) (h : x * x = 0) : Aˣ where
  val := 1 + x
  inv := 1 + -x
  val_inv := by rw [square_zero_add _ _ (by rw [mul_neg, h, neg_zero]), add_neg_cancel, add_zero]
  inv_val := by rw [square_zero_add _ _ (by rw [neg_mul, h, neg_zero]), neg_add_cancel, add_zero]

variable {ι R T : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R] [Monoid T]

/-- Add prescribed left multiples of row i to all the other rows at once. -/
def shear (i : ι) (v : ι → R) (hv : v i = 0) : GL ι R :=
  unipotent _ (shear_square i v hv)

/-- The columns in s have no off-diagonal entries. -/
def Clean (A : GL ι R) (s : Finset ι) : Prop :=
  ∀ j ∈ s, ∀ k, k ≠ j → A.val k j = 0

theorem clean_shear {s : Finset ι} {A : GL ι R} (h : Clean A s)
    (i : ι) (hi : i ∉ s) (v : ι → R) (hv : v i = 0) : Clean (shear i v hv * A) s := by
  intro j hj k hk
  have hij : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
  exact (shear_preserves i j v A.val (h j hj i hij) k).trans (h j hj k hk)

variable (φ : GL ι R →* T)
  (hφ : ∀ (i : ι) (v : ι → R) (hv : v i = 0), φ (shear i v hv) = 1)

include hφ in
/-- A row outside the previously cleared columns supplies a pivot, so
adding it to a row with zero diagonal does not disturb any of those columns. -/
theorem make_pivot {A : GL ι R} {s : Finset ι} (h : Clean A s) (i : ι) (hi : i ∉ s) :
    ∃ B : GL ι R, φ B = φ A ∧ Clean B s ∧ B.val i i ≠ 0 := by
  by_cases hz : A.val i i = 0
  · obtain ⟨k, hk, ha⟩ := pivot_outside A.val A.inv A.inv_val i s hi h
    have hki : k ≠ i := fun he ↦ ha (he.symm ▸ hz)
    let v : ι → R := fun j ↦ if j = i then 1 else 0
    have hv : v k = 0 := if_neg hki
    refine ⟨shear k v hv * A, ?_, clean_shear h k hk v hv, ?_⟩
    · rw [map_mul, hφ, one_mul]
    · have ht : (shear k v hv * A).val i i = A.val i i + v i * A.val k i :=
        shear_mul k v A.val i i
      rw [ht, hz, zero_add, show v i = 1 from if_pos rfl, one_mul]
      exact ha
  · exact ⟨A, rfl, h, hz⟩

include hφ in
theorem extend_clean {A : GL ι R} {s : Finset ι} (h : Clean A s) (i : ι) (hi : i ∉ s) :
    ∃ B : GL ι R, φ B = φ A ∧ Clean B (insert i s) := by
  obtain ⟨B, hb, hs, hp⟩ := make_pivot φ hφ h i hi
  let v : ι → R := fun k ↦ if k = i then 0 else -B.val k i * (B.val i i)⁻¹
  have hv : v i = 0 := if_pos rfl
  refine ⟨shear i v hv * B, by rw [map_mul, hφ, one_mul, hb], ?_⟩
  intro j hj k hk
  rcases Finset.mem_insert.mp hj with heq | hj
  · subst j
    exact clear_column_entry i k B.val hp hk
  · exact clean_shear hs i hi v hv j hj k hk

include hφ in
/-- A monoid homomorphism trivial on shears takes every value on
diagonal matrices. This includes the empty matrix. -/
theorem diagonal_image (A : GL ι R) :
    ∃ u : ι → Rˣ, φ A = φ (Matrix.GeneralLinearGroup.diagonal u) := by
  have h : ∀ s : Finset ι, ∃ B : GL ι R, φ B = φ A ∧ Clean B s := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A, rfl, fun j hj ↦ (Finset.notMem_empty j hj).elim⟩
    | @insert i s hi ih =>
      obtain ⟨B, hb, hs⟩ := ih
      obtain ⟨C, hc, ht⟩ := extend_clean φ hφ hs i hi
      exact ⟨C, hc.trans hb, ht⟩
  obtain ⟨B, hb, hs⟩ := h Finset.univ
  have ht : ∀ j k, k ≠ j → B.val k j = 0 := fun j ↦ hs j (Finset.mem_univ j)
  let u : ι → Rˣ := fun i ↦ Units.mk0 _ (diagonal_ne_zero B.val B.inv B.inv_val i (ht i))
  have hu : B = Matrix.GeneralLinearGroup.diagonal u := Units.ext (diagonal_of_clean B.val ht)
  exact ⟨u, hb.symm.trans (congrArg φ hu)⟩

end BMSZ.Theory.Paper.JAMS.Elimination
