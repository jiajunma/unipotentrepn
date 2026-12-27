import CombUnipotent.Cartans.RealParameterSpSplit

/-! # The compact determinant on a genuine metaplectic Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

open Analysis.Symplectic.OrthogonalSum

theorem det_of_coordinates {I : Type} [Fintype I] (P : V ≃ₗ[ℂ] (I → ℂ))
    (g : Module.End ℂ V) (w : I → ℂ)
    (h : ∀ x i, P (g x) i = P x i * w i) : LinearMap.det g = ∏ i, w i := by
  let b := Pi.basisFun ℂ I
  have he : LinearMap.toMatrix b b (P.conj g) = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change P (g (P.symm (b j))) i = _
    rw [h,P.apply_symm_apply]
    by_cases hj : i = j <;> simp [b,hj]
  rw [← LinearMap.det_conj g P]
  change LinearMap.det (P.conj g) = _
  rw [← LinearMap.det_toMatrix b,he,Matrix.det_diagonal]

omit [Fintype A] in
theorem pair_prod (z : Base t k A) :
    (∏ i : Doubled (Fin t), z.val (active (inl i))) = 1 := by
  rw [Fintype.prod_prod_type]
  apply prod_eq_one
  intro i _
  rw [Fintype.prod_bool,mul_comm]
  exact z.property.1 (inl (i,false),false)

theorem active_prod (g : H) (hg : g.val ∈ C.compactGroup) :
    (∏ i, (p.torus g).val (active i)) = factor t k A (p.torus g) := by
  rw [Fintype.prod_sum_type,pair_prod,one_mul,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏ j, eval (p.torus g) (compactAxis j)) *
      (∏ j : Fin 0, (p.torus g).val (active (inr (inl (inr j))))) *
      (∏ a, eval (p.torus g) (inr (inr a))) = Cover.determinant A (component (p.torus g)) * _
  simp only [Fintype.prod_empty,mul_one]
  rw [mul_comm]
  congr 1
  simp [compact_split p g hg,Cover.determinant]

theorem actual_factor [FiniteDimensional ℂ V] (g : H) (hg : g.val ∈ C.compactGroup) :
    LinearMap.det (Analysis.Symplectic.OrthogonalSum.positive C ⟨g.val,hg.1⟩) = factor t k A (p.torus g) := by
  rw [det_grade _ _ hg,← active_prod p g hg]
  apply det_of_coordinates (coordinates p)
  intro x i
  rw [coordinates_apply,coordinates_apply]
  exact congrFun (p.torus_apply g x.val) _

end BMSZ.Counting.CartanSp.Meta
