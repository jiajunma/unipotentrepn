import CombUnipotent.Howe.HarishLower

/-! # The opposite flag via an isometry acting by negative transpose -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

theorem gram_transpose_inverse (hc : classicalSize f n) :
    f.gram n * (f.gram n)ᵀ = 1 := by
  have he : (f.gram n)ᵀ = (f.gram n)ᴴ := by
    ext i j
    simp only [transpose_apply,conjTranspose_apply]
    by_cases he : j.val+i.val+1 = n <;> by_cases hj : j.val < n/2 <;>
      cases f <;> simp [gram,he,hj]
  rw [he]
  apply gram_unit
  rcases hc with rfl|⟨rfl,_⟩ <;> decide

def flagExchange (hc : classicalSize f n) : f.fullGroup n := by
  have h := gram_transpose_inverse hc
  have k : (f.gram n)ᵀ * f.gram n = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp h
  refine ⟨⟨f.gram n,(f.gram n)ᵀ,h,k⟩,?_⟩
  change (f.gram n)ᵀ * f.gram n * f.gram n = f.gram n
  rw [k,one_mul]

theorem flagExchange_apply (hc : classicalSize f n) (x : f.Lie n) :
    (onLie (flagExchange hc) x).val = -x.valᵀ := by
  have hx := x.property
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule] at hx
  change x.valᵀ * f.gram n = f.gram n * (-x.val) at hx
  rw [mul_neg] at hx
  change f.gram n * x.val * (f.gram n)ᵀ = -x.valᵀ
  rw [← neg_eq_iff_eq_neg.mpr hx,neg_mul,mul_assoc,gram_transpose_inverse hc,mul_one]

end BMSZ.Theory.Paper.JAMS.Family
