import CombUnipotent.Theory.MixedParameterRowLength

/-! # Rows and columns fixed during compact elimination -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {R : Type} [DivisionRing R]

/-- Previously treated indices are left unchanged in both coordinates. -/
def Fixed (g : GL ι R) (i : ι) : Prop :=
  (∀ j, g.val i j = (1 : Matrix ι ι R) i j) ∧
  ∀ j, g.val j i = (1 : Matrix ι ι R) j i

variable {g t : GL ι R} {i : ι}

theorem Fixed.mul (hg : Fixed g i) (ht : Fixed t i) : Fixed (g*t) i := by
  constructor
  · intro j
    change (g.val*t.val) i j = _
    rw [Matrix.mul_apply]
    simp_rw [hg.1]
    rw [← Matrix.mul_apply,one_mul,ht.1]
  intro j
  change (g.val*t.val) j i = _
  rw [Matrix.mul_apply]
  simp_rw [ht.2]
  rw [← Matrix.mul_apply,mul_one,hg.2]

theorem row_ne (g : GL ι R) (i : ι) : g.val i ≠ 0 := by
  intro he
  have h := congrArg (fun a : Matrix ι ι R ↦ a i i) g.val_inv
  have e (j) : g.val i j = 0 := congrFun he j
  simp [Matrix.mul_apply,e] at h

end Reduction
namespace Reduction
variable {ι : Type} [Fintype ι]
    {R : Type} [NormedDivisionRing R] [StarRing R] [NormedAlgebra ℝ R]
    (hs : ∀ x : R, x * star x = algebraMap ℝ R (‖x‖ ^ 2))

variable [DecidableEq ι]

include hs in
theorem clear_row (g : GL ι R) (i : ι) :
    ∃ r : ℝ, r ≠ 0 ∧ ∃ k : (embed ι R).range,
      (g*k.val).val i = Pi.single i (algebraMap ℝ R r) ∧
      ∀ j, j ≠ i → Fixed g j → Fixed k.val j := by
  obtain ⟨r,hr,e⟩ := pivot hs _ (row_ne g i)
  obtain ⟨k,hk,hf⟩ := align (g.val i) (Pi.single i (algebraMap ℝ R r))
    (e.trans (scalar_single i _).symm) (definite hs)
  refine ⟨r,hr,⟨_,k,rfl⟩,?_,?_⟩
  · exact hk
  intro j hji hj
  obtain ⟨a,b⟩ := hf j ((hj.2 i).trans (Matrix.one_apply_ne hji.symm))
    (Pi.single_eq_of_ne hji _)
  exact ⟨b,a⟩

end Reduction
end BMSZ.Theory.MixedParameter.Segment
