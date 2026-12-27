import CombUnipotent.Theory.GLPrincipalQuotient
import CombUnipotent.CountingProof.BlockSignsInduction

/-! # Signs on the compact coordinates of the real GL blocks -/

noncomputable section

namespace BMSZ.Theory.GLPrincipal
open scoped Classical ComplexConjugate
open MeasureTheory

open GLUnitary (standard block signDet Piece realCharacter line)
open GoodUnitary (Slots)
open Matrix TypeA Orbit Counting.BlockSigns

variable {b : DualPart} {hb : b.SortedGE}

/-- Product of the real general linear groups in (2.4). -/
abbrev Factors (b : DualPart) := GLUnitary.Levi b ℝ

/-- The upper triangular subgroup in every factor. -/
def upper (b : DualPart) : Subgroup (Factors b) where
  carrier := {g | ∀ j, (g j).val.BlockTriangular id}
  one_mem' := fun _ ↦ Matrix.blockTriangular_one
  mul_mem' ha hb j := (ha j).mul (hb j)
  inv_mem' h j := GLUnitary.upper_inverse (h j)

def diagonal (g : upper b) (i : Slots b) : ℝ := (g.val i.1).val i.2 i.2

theorem diagonal_product (g : upper b) (j : Fin b.length) :
    (g.val j).val.det = ∏ i : Piece b j, diagonal g ⟨j,i⟩ :=
  Matrix.det_of_isUpperTriangular (g.property j)

theorem diagonal_ne (g : upper b) (i : Slots b) : diagonal g i ≠ 0 := by
  obtain ⟨j,i⟩ := i
  have h := GeneralLinearGroup.det_ne_zero (g.val j)
  rw [diagonal_product] at h
  exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)

/-- The characters of the factors independent of the unipotent radical. -/
def signs (p : AR (diagram b hb)) : Factors b →* ℂ where
  toFun g := ∏ j : Fin b.length, if p.sign j then signDet _ (g j) else 1
  map_one' := by simp
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp

theorem signs_continuous (p : AR (diagram b hb)) : Continuous (signs p) := by
  refine continuous_finsetProd (f := fun (j : Fin b.length) (g : Factors b) ↦
    if p.sign j then signDet _ (g j) else 1) Finset.univ ?_
  intro j _
  by_cases hj : p.sign j
  · simp only [hj,ite_true]
    exact GLUnitary.signDet_continuous.comp (continuous_apply j)
  · simp only [hj]
    exact continuous_const

/-- Inflation along the concrete Levi map recovers exactly the previously
defined GL character. -/
theorem signs_project (p : AR (diagram b hb)) :
    (signs p).comp (GLUnitary.project b ℝ) = realCharacter p := rfl

/-- A compact sign as a scalar on a nonzero diagonal entry. -/
def sgn (x : ℝ) : ℂ := ((x / |x| : ℝ) : ℂ)

theorem sgn_eq {x : ℝ} (hx : x ≠ 0) : sgn x = if 0 < x then 1 else -1 := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [sgn,abs_of_neg h,div_neg_eq_neg_div,div_self hx,ite_eq_right h.not_gt]
    simp
  · rw [sgn,abs_of_pos h,div_self hx,ite_eq_left h,Complex.ofReal_one]

theorem sign_product (g : upper b) (j : Fin b.length) :
    signDet _ (g.val j) = ∏ i : Piece b j, sgn (diagonal g ⟨j,i⟩) := by
  rw [GLUnitary.signDet_apply,← sgn_eq (GeneralLinearGroup.det_ne_zero _),diagonal_product]
  simp only [sgn,← Complex.ofReal_prod,← Finset.prod_div_distrib,Finset.abs_prod]

/-- Single-coordinate sign factors from the painting, before ordering
the trivial blocks first. -/
theorem signs_diagonal (p : AR (diagram b hb)) (g : upper b) :
    signs p g.val = ∏ i : Slots b, if p.sign i.1 then sgn (diagonal g i) else 1 := by
  change (∏ j : Fin b.length, if p.sign j then signDet _ (g.val j) else 1) = _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  cases hj : p.sign j <;> simp [hj,sign_product]
  rfl

end BMSZ.Theory.GLPrincipal
