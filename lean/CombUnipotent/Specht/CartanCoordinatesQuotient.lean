import CombUnipotent.Specht.CartanCoordinatesGroup

/-!
# The real Weyl group as a quotient of the matrix normalizer

The support projection is a split surjection with kernel the diagonal
centralizer. The two colours on the split part therefore specify a
subgroup of this quotient, with the same one parity condition.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv SignedPerm Paired Roots
open scoped Classical

variable {t s r : ℕ} {K : Type} [DecidableEq K] [Fintype K]

/-- The support permutation before correcting for the row-vector convention. -/
def rowSupport (a : matrixGroup t s r K) : realWeyl t s r K :=
  ((hasSupport_iff _).mp a.prop).choose

theorem has_rowSupport (a : matrixGroup t s r K) : HasSupport a.val.val (rowSupport a) :=
  ((hasSupport_iff _).mp a.prop).choose_spec

private theorem trivial_support : HasSupport (1 : Mat t s r K) 1 := by
  refine ⟨fun _ ↦ 1,⟨by intro; simp,by intro; simp⟩,?_⟩
  ext i j
  rw [map_one,matrix_apply,Matrix.one_apply]
  rfl

/-- The inverse row support is multiplicative for ordinary matrix multiplication. -/
def projection (t s r : ℕ) (K : Type) [DecidableEq K] [Fintype K] :
    matrixGroup t s r K →* realWeyl t s r K where
  toFun a := (rowSupport a)⁻¹
  map_one' := by
    rw [(has_rowSupport _).unique trivial_support,inv_one]
  map_mul' a b := by
    rw [(has_rowSupport (a * b)).unique ((has_rowSupport a).mul (has_rowSupport b)),
      mul_inv_rev]

private def representative (u : realWeyl t s r K) : Mat t s r K :=
  matrix (weight t s r K u⁻¹) (fun _ ↦ 1)

private theorem representative_mul (u v : realWeyl t s r K) :
    representative (u * v) = representative u * representative v := by
  simp only [representative,mul_inv_rev,matrix_mul,one_mul]

private theorem representative_one : representative (1 : realWeyl t s r K) = 1 := by
  ext i j
  rw [representative,inv_one,map_one,matrix_apply,Matrix.one_apply]
  rfl

private theorem representative_support (u : realWeyl t s r K) :
    HasSupport (representative u) u⁻¹ := by
  exact ⟨fun _ ↦ 1,⟨by intro; simp,by intro; simp⟩,rfl⟩

/-- A section by real permutation matrices. -/
def sectionMap (t s r : ℕ) (K : Type) [DecidableEq K] [Fintype K] :
    realWeyl t s r K →* matrixGroup t s r K where
  toFun u := ⟨⟨representative u,representative u⁻¹,
    by rw [← representative_mul,mul_inv_cancel,representative_one],
    by rw [← representative_mul,inv_mul_cancel,representative_one]⟩,
    (hasSupport_iff _).mpr ⟨_,representative_support u⟩⟩
  map_one' := Subtype.ext (Units.ext representative_one)
  map_mul' u v := Subtype.ext (Units.ext (representative_mul u v))

theorem projection_section (u : realWeyl t s r K) :
    projection t s r K (sectionMap t s r K u) = u := by
  change (rowSupport _)⁻¹ = _
  rw [(has_rowSupport _).unique (representative_support u),inv_inv]

theorem projection_surjective : Function.Surjective (projection t s r K) :=
  fun u ↦ ⟨_,projection_section u⟩

theorem projection_kernel (a : matrixGroup t s r K) :
    a ∈ (projection t s r K).ker ↔ Centralizes a.val.val := by
  change (rowSupport a)⁻¹ = 1 ↔ _
  rw [inv_eq_one]
  constructor
  · intro h
    obtain ⟨z,_,he⟩ := has_rowSupport a
    rw [h,map_one] at he
    apply (centralizes_iff _).mpr
    refine ⟨z,he.trans ?_⟩
    ext i j
    rw [matrix_apply,Matrix.diagonal_apply]
    rfl
  · intro h
    obtain ⟨z,hz,he⟩ := (centralizer _).mp ⟨a.prop.1,h⟩
    apply (has_rowSupport a).unique
    refine ⟨z,hz,he.trans ?_⟩
    ext i j
    rw [map_one,matrix_apply,Matrix.diagonal_apply]
    rfl

/-- The first isomorphism theorem with the diagonal centralizer as kernel. -/
def quotientEquiv (t s r : ℕ) (K : Type) [DecidableEq K] [Fintype K] :
    (matrixGroup t s r K ⧸ (projection t s r K).ker) ≃* realWeyl t s r K :=
  QuotientGroup.quotientKerEquivOfSurjective _ projection_surjective

end BMSZ.Counting.Wreath.TypeD.Lines
