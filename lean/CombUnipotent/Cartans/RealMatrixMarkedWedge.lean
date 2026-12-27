import CombUnipotent.Cartans.RealMatrixMarkedTransport

/-! # Transporting an oriented family forces determinant one on the original vector space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n} {x y : Marked ω e o} {f : V ≃ₗ[ℂ] V}

open RealTorus

theorem transport_vectors (g : N t s r A) (z : Diagonal t s r A)
    (hm : matrixOf (x.place.through y.place f) = representative g z)
    (hc : carries (representative g z) x.param y.param) (i : Fin (2*n)) :
    f (flag x.place o x.param.chart i) =
      z.val (lines o x.param.chart i) • flag y.place o y.param.chart i := by
  let p := onLines (CartanB.realIncl g)
  let u := lines o x.param.chart i
  let v := lines o y.param.chart i
  have hp : p u = v := by
    have hh : representative g z u v ≠ 0 := hc.1 ((slots o).symm i)
    by_contra hn
    exact hh ((matrix_apply _ _ _ _).trans (ite_eq_right hn))
  apply y.place.P.map.injective
  rw [← x.place.through_map y.place,flag_map,map_smul,flag_map]
  change x.place.through y.place f (letter u) = z.val u • letter v
  funext j
  rw [letter,← matrixOf_entry,hm,Pi.smul_apply,letter_apply,smul_eq_mul]
  change matrix p z.val u j = _
  rw [matrix_apply,hp]
  by_cases h : v = j <;> simp [h,Ne.symm]

theorem volume_det (hf : Sends C f x.group y.group)
    (hc : carries (matrixOf (x.place.through y.place f)) x.param y.param) :
    LinearMap.det f.toLinearMap = 1 := by
  obtain ⟨⟨g,z⟩,hm,_⟩ := (normalizer _).mp
    ⟨through_orthogonal x.place y.place hf.real,through_normalizes x.place y.place hf⟩
  rw [hm] at hc
  have he : f.toLinearMap ∘ flag x.place o x.param.chart =
      fun i ↦ z.val (lines o x.param.chart i) • flag y.place o y.param.chart i :=
    funext (transport_vectors g z hm hc)
  have hx := (compatible_iff _ _ _ _).mp x.oriented
  have hy := (compatible_iff _ _ _ _).mp y.oriented
  have h := ω.b.det_comp f.toLinearMap (flag x.place o x.param.chart)
  rw [he,ω.b.det.map_smul_univ,(lines o x.param.chart).prod_comp,
    reciprocal_prod z.property.1,one_smul,hx,hy,mul_one] at h
  exact h.symm

end BMSZ.Counting.RealMatrix.TypeDModel
