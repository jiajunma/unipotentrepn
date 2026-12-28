import CombUnipotent.Theory.MixedParameterRowCharacter

/-! # The elementary operations respect the prescribed block flag -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Type} [DivisionRing R] [Algebra ℝ R]


theorem normalize (t : GL ι R) (i : ι) (r : ℝˣ)
    (e : t.val i = Pi.single i (algebraMap ℝ R r.val)) (l : ι) :
    (dilation R i r⁻¹ * t).val i l = (1 : Matrix ι ι R) i l := by
  rw [dilation_mul,e,Pi.single_apply,Matrix.one_apply]
  by_cases hl : l = i
  · subst l
    simp only [ite_true]
    rw [← map_mul,show (r⁻¹).val * r.val = 1 from r.inv_val, map_one]
  simp [hl,Ne.symm hl]

variable {α : Type} [LinearOrder α] (a : ι → α)

theorem dilation_tri (i : ι) (r : ℝˣ) :
    (dilation R i r).val.BlockTriangular a := by
  intro j l h
  have hj : j ≠ l := by rintro rfl; exact lt_irrefl _ h
  rw [dilation_val,diagonal_apply_ne _ hj]

omit [Algebra ℝ R] in
theorem shear_tri (i : ι) (v : ι → R) (hv : v i = 0)
    (hz : ∀ j, a i < a j → v j = 0) : (shear i v hv).val.BlockTriangular a := by
  intro j l h
  have hj : j ≠ l := by rintro rfl; exact lt_irrefl _ h
  rw [shear_apply,Matrix.one_apply_ne hj,zero_add]
  split
  · subst l
    exact hz j h
  rfl

omit [Algebra ℝ R] in
theorem clear_column (x : GL ι R) (i : ι)
    (e : ∀ j, x.val i j = (1 : Matrix ι ι R) i j)
    (v : ι → R) (hv : v i = 0)
    (hv' : ∀ j, v j = (1 : Matrix ι ι R) j i - x.val j i) :
    Fixed (shear i v hv * x) i := by
  constructor
  · intro j
    rw [shear_mul,e,hv,zero_mul,add_zero]
  intro j
  rw [shear_mul,e,Matrix.one_apply_eq,mul_one,hv']
  abel

end Reduction
end BMSZ.Theory.MixedParameter.Segment
