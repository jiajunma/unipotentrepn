import CombUnipotent.Theory.MixedParameterRowFixed

/-! # Clearing a column by one unipotent transformation -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Type} [DivisionRing R]

def column (i : ι) (v : ι → R) : Matrix ι ι R :=
  Matrix.of fun j l ↦ if l = i then v j else 0

omit [Fintype ι] in
theorem column_apply (i : ι) (v : ι → R) (j l) :
    column i v j l = if l = i then v j else 0 := rfl

theorem column_mul (i : ι) (v : ι → R) (A : Matrix ι ι R) (j l) :
    (column i v * A) j l = v j * A i l := by
  simp [Matrix.mul_apply,column_apply,ite_mul]

theorem column_square {i : ι} (v : ι → R) (hv : v i = 0) :
    column i v * column i v = 0 := by
  ext j l
  simp [column_mul,column_apply,hv]

def shear (i : ι) (v : ι → R) (hv : v i = 0) : GL ι R where
  val := 1 + column i v
  inv := 1 - column i v
  val_inv := by rw [add_mul,one_mul,mul_sub,mul_one,column_square v hv]; abel
  inv_val := by rw [sub_mul,one_mul,mul_add,mul_one,column_square v hv]; abel

theorem shear_apply (i : ι) (v : ι → R) (hv : v i = 0) (j l) :
    (shear i v hv).val j l = (1 : Matrix ι ι R) j l + if l = i then v j else 0 := rfl

theorem shear_mul (i : ι) (v : ι → R) (hv : v i = 0) (g : GL ι R) (j l) :
    (shear i v hv*g).val j l = g.val j l + v j * g.val i l := by
  change ((1 + column i v) * g.val) j l = _
  rw [add_mul,one_mul,Matrix.add_apply,column_mul]

theorem shear_fixed (i : ι) (v : ι → R) (hv : v i = 0) (j : ι)
    (e : v j = 0) (ne : j ≠ i) : Fixed (shear i v hv) j := by
  constructor <;> intro l <;> simp [shear_apply,e,ne]

end Reduction
end BMSZ.Theory.MixedParameter.Segment
