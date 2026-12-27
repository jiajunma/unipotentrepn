import CombUnipotent.Theory.OrthogonalCartanDiagonal

/-! # The determinant of every centralizing isometry on the split planes -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

variable {n r : ℕ}

open GenuineCartan (first second CarriesAxis eigen_first eigen_second test scale_first scale_second)

theorem paired (i : Fin n) : pair (first i) (second i) = 1 := by
  simp [pair,first,second]

theorem paired_scale (x y : Plane n) (u v : ℂ) :
    pair (u • x) (v • y) = u * v * pair x y := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

def weight (c : Fin n → ℂ) : Coord n →ₗ[ℂ] Coord n := (Matrix.diagonal c).mulVecLin

theorem weight_single (c : Fin n → ℂ) (j : Fin n) :
    weight c (Pi.single j 1) = c j • Pi.single j 1 := by
  funext i
  rw [weight,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
  by_cases h : i = j <;> simp [h]

theorem centralizes {f : Plane n ≃ₗ[ℂ] Plane n} (h : CarriesAxis f id)
    (hf : ∀ x y, pair (f x) (f y) = pair x y) : LinearMap.det f.toLinearMap = 1 := by
  let a (i : Fin n) := (f (first i)).1 i
  let b (i : Fin n) := (f (second i)).2 i
  have ha (i) : f (first i) = a i • first i := by
    apply eigen_first
    rw [← show f (scale (test i) (first i)) = scale (test i) (f (first i)) from h _ _,
      scale_first,map_smul]
  have hb (i) : f (second i) = b i • second i := by
    apply eigen_second
    rw [← show f (scale (test i) (second i)) = scale (test i) (f (second i)) from h _ _,
      scale_second,map_smul]
  have hp (i) : a i * b i = 1 := by
    have := hf (first i) (second i)
    rw [ha,hb,paired_scale,paired,mul_one] at this
    exact this
  let M := (weight a).prodMap (weight b)
  have hl : f.toLinearMap.comp (LinearMap.inl ℂ _ _) = M.comp (LinearMap.inl ℂ _ _) := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change f (first i) = (weight a (Pi.single i 1),weight b 0)
    rw [ha,weight_single,map_zero]
    exact Prod.ext rfl (smul_zero _)
  have hr : f.toLinearMap.comp (LinearMap.inr ℂ _ _) = M.comp (LinearMap.inr ℂ _ _) := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change f (second i) = (weight a 0,weight b (Pi.single i 1))
    rw [hb,weight_single,map_zero]
    exact Prod.ext (smul_zero _) rfl
  have hu : f.toLinearMap = M := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [show (x,y) = (x,0) + ((0 : Coord n),y) by simp,map_add,map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hl x) (LinearMap.congr_fun hr y)
  rw [hu]
  unfold M weight
  rw [LinearMap.det_prodMap,Matrix.det_mulVecLin,Matrix.det_mulVecLin,Matrix.det_diagonal,
    Matrix.det_diagonal,← Finset.prod_mul_distrib]
  simp [hp]

theorem axis_det (a : Torus n) (r : ℕ) : LinearMap.det (axis n r a).val.toLinearMap = 1 := by
  let M := (GenuineCartan.linear a).toLinearMap.prodMap (LinearMap.id : Module.End ℂ (Coord r))
  have hc : CarriesAxis (GenuineCartan.linear a) id := by
    intro b x
    change scale a (scale b x) = scale b (scale a x)
    rw [← GenuineCartan.scale_mul,← GenuineCartan.scale_mul,mul_comm]
  calc
    _ = LinearMap.det M := LinearMap.det_conj M (witt n r)
    _ = 1 := by
      unfold M
      rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
      exact centralizes hc (pair_scale a)

end BMSZ.Theory.OrthogonalCartan
