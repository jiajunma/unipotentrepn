import CombUnipotent.Theory.MixedParameterRowShear

/-! # Individual real dilations of coordinates in a division algebra -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Type} [DivisionRing R] [Algebra ℝ R]

def realDiag (ι : Type) [DecidableEq ι] [Fintype ι] (R : Type) [DivisionRing R]
    [Algebra ℝ R] : (ι → ℝˣ) →* GL ι R where
  toFun v := GeneralLinearGroup.diagonal (fun j ↦ Units.map (algebraMap ℝ R).toMonoidHom (v j))
  map_one' := by
    rw [show (fun j : ι ↦ Units.map (algebraMap ℝ R).toMonoidHom ((1 : ι → ℝˣ) j)) = 1
      from funext fun _ ↦ map_one _,map_one]
  map_mul' v w := by
    rw [← map_mul]
    exact congrArg GeneralLinearGroup.diagonal (funext fun _ ↦ map_mul _ _ _)

theorem realDiag_val (v : ι → ℝˣ) :
    (realDiag ι R v).val = Matrix.diagonal (fun j ↦ algebraMap ℝ R (v j).val) := rfl

def dilation (R : Type) [DivisionRing R] [Algebra ℝ R] (i : ι) (r : ℝˣ) : GL ι R :=
  realDiag ι R (fun j ↦ if j = i then r else 1)

theorem dilation_val (i : ι) (r : ℝˣ) :
    (dilation R i r).val = Matrix.diagonal
      (fun j ↦ if j = i then algebraMap ℝ R r.val else 1) := by
  rw [dilation,realDiag_val]
  congr 1
  funext j
  split <;> simp

theorem dilation_mul (i : ι) (r : ℝˣ) (g : GL ι R) (j l) :
    (dilation R i r * g).val j l =
      (if j = i then algebraMap ℝ R r.val else 1) * g.val j l := by
  change ((dilation R i r).val * g.val) j l = _
  rw [dilation_val,diagonal_mul]

theorem dilation_fixed (i : ι) (r : ℝˣ) {j} (h : j ≠ i) :
    Fixed (dilation R i r) j := by
  constructor <;> intro l <;> rw [dilation_val,diagonal_apply,Matrix.one_apply]
  · simp [h]
  split <;> simp_all

end Reduction
end BMSZ.Theory.MixedParameter.Segment
