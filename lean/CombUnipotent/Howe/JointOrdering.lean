import CombUnipotent.Howe.JointContraction

/-!
# Trace correction and the two off-diagonal blocks

Order the variables in the contraction formula. The block on the
lowering vectors is minus the transpose of the one on the raising
vectors. Reordering it contributes the diagonal trace.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)

def linearPart (Y : Module.End ℂ E) (i j : ι) := up b i (Y (b.e j))
def lowerPart (Y : Module.End ℂ E) (i j : ι) := down b i (Y (b.e j))
def raisePart (Y : Module.End ℂ E) (i j : ι) := up b i (Y (b.f j))

def contract (D : ι → ι → ℂ) (p : Poly ι) :=
  ∑ i, ∑ j, D i j • pderiv i (pderiv j p)

def create (R : ι → ι → ℂ) (p : Poly ι) :=
  ∑ i, ∑ j, R i j • (X i * (X j * p))

def diagonalSum (A : ι → ι → ℂ) := ∑ i, A i i

theorem opposite_block {Y : Module.End ℂ E} (hy : Y ∈ H.g) (i j : ι) :
    down b i (Y (b.f j)) = -linearPart b Y j i := by
  change -2*I*H.B (b.e i) (Y (b.f j)) = -(2*I*H.B (b.f j) (Y (b.e i)))
  rw [H.B_swap,b.skew,neg_one_mul,eq_neg_of_add_eq_zero_left (hy (b.f j) (b.e i))]
  ring

theorem first_sum (Y : Module.End ℂ E) (p : Poly ι) :
    ∑ j, letters b (Y (b.e j)) (pderiv j p) =
      field (linearPart b Y) p + contract (lowerPart b Y) p := by
  simp only [letters_apply,sum_add_distrib,field,contract,linearPart,lowerPart]
  apply congrArg₂ (· + ·)
  · rw [sum_comm]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm]
  rw [sum_comm]

theorem ordering (A : ι → ι → ℂ) (p : Poly ι) :
    ∑ j, ∑ i, A j i • pderiv i (X j * p) =
      diagonalSum A • p + field A p := by
  have he (i j : ι) : pderiv i (X j * p) =
      (if j = i then p else 0) + pderiv i p * X j := by
    rw [pderiv_mul]
    by_cases h : j = i
    · simp [h,mul_comm]
    simp [h,mul_comm]
  simp only [he,smul_add,sum_add_distrib,smul_ite,smul_zero,sum_ite_eq,mem_univ,
    ite_true,diagonalSum,sum_smul,field]

theorem second_sum {Y : Module.End ℂ E} (hy : Y ∈ H.g) (p : Poly ι) :
    ∑ j, letters b (Y (b.f j)) (X j * p) =
      create (raisePart b Y) p - (diagonalSum (linearPart b Y) • p + field (linearPart b Y) p) := by
  simp only [letters_apply,opposite_block b hy,neg_smul,sum_add_distrib,sum_neg_distrib,
    ordering,sub_eq_add_neg]
  rw [sum_comm]
  rfl

end BMSZ.Howe.JointTest
