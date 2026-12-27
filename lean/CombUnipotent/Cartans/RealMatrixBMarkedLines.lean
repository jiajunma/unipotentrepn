import CombUnipotent.Cartans.RealMatrixBMarked

/-! # Labelled nonzero weight lines determine the change of charts in type B -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

variable {x y : Marked C pos e o} {f : V ≃ₗ[ℂ] V}

open RealTorus (Diagonal)

theorem from_lines (h : x.sameLines y f) :
    transports (matrixOf (x.place.through y.place f)) x.param.chart y.param.chart := by
  intro u
  obtain ⟨c,hc,he⟩ := h u
  let i : LinesOf t s r A ⊕ Unit := inl (onLines x.param.chart u)
  let j : LinesOf t s r A ⊕ Unit := inl (onLines y.param.chart u)
  have hm : x.place.through y.place f (letter i) = c • letter j := by
    have hv := congrArg y.place.P.map he
    rw [← x.place.through_map y.place,Marked.vector_eq,map_smul,Marked.vector_eq] at hv
    exact hv
  change matrixOf _ i j ≠ 0
  rw [matrixOf_entry]
  change x.place.through y.place f (letter i) j ≠ 0
  rw [hm,Pi.smul_apply,smul_eq_mul,letter_apply,ite_eq_left rfl,mul_one]
  exact hc

theorem transport_vectors (g : N t s r A) (z : Diagonal t s r A)
    (hm : matrixOf (x.place.through y.place f) = representative g z)
    (hc : transports (representative g z) x.param.chart y.param.chart) :
    x.sameLines y f := by
  intro i
  let u := onLines x.param.chart i
  let v := onLines y.param.chart i
  let p := onLines (realIncl g)
  have hp : p u = v := by
    have hh : matrix p z.val u v ≠ 0 := hc i
    by_contra hn
    exact hh ((matrix_apply _ _ _ _).trans (ite_eq_right hn))
  refine ⟨z.val u,left_ne_zero_of_mul_eq_one (z.property.1 _),?_⟩
  apply y.place.P.map.injective
  rw [← x.place.through_map y.place,Marked.vector_eq,map_smul,Marked.vector_eq]
  change x.place.through y.place f (letter (inl u)) = z.val u • letter (inl v)
  funext j
  rw [letter,← matrixOf_entry,hm,Pi.smul_apply,letter_apply,smul_eq_mul]
  rcases j with j|j
  · change matrix p z.val u j = _
    rw [matrix_apply,hp]
    by_cases h : v = j <;> simp [h,Ne.symm]
  · simp [representative,augment]

end BMSZ.Counting.RealMatrix.TypeBModel
