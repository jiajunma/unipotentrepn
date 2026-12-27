import CombUnipotent.Analysis.CartanTangentRotation

/-!
# Tangent vectors of compact paths from a linear test on group elements
-/

noncomputable section
namespace BMSZ.Analysis.Polar

variable {G E B : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]

theorem tangent_mem (S : Submodule ℝ B) {f h : E → B} {x : E}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (h₁ : f x = 1) (h₂ : h x = 1) (hinv : ∀ y, f y * h y = 1)
    (hs : ∀ y, f y - h y ∈ S) (v : E) : fderiv ℝ f x v ∈ S := by
  have he := fderiv_mul' hf hh
  rw [show f*h = (fun _ ↦ 1) from funext hinv,fderiv_const_apply,h₁,h₂,
    MulOpposite.op_one,one_smul,one_smul] at he
  have hn : fderiv ℝ h x = -fderiv ℝ f x := eq_neg_of_add_eq_zero_left he.symm
  have : IsClosed (S : Set B) := S.isClosed_of_finiteDimensional
  have : Fact (IsClosed (S : Set B)) := ⟨this⟩
  let Q := LinearMap.toContinuousLinearMap S.mkQ
  have hq : Q ∘ (f - h) = fun _ ↦ 0 := funext fun y ↦ (Submodule.Quotient.mk_eq_zero S).mpr (hs y)
  have hz := (Q.comp_hasFDerivAt (hf.hasFDerivAt.sub hh.hasFDerivAt)).fderiv
  rw [hq,fderiv_const_apply,hn,sub_neg_eq_add] at hz
  have hu := DFunLike.congr_fun hz v
  change 0 = Q (fderiv ℝ f x v + fderiv ℝ f x v) at hu
  rw [← two_smul ℝ,map_smul] at hu
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact (smul_eq_zero.mp hu.symm).resolve_left two_ne_zero

variable (ρ : G →* B) (S : Submodule ℝ B)
  (hs : ∀ g, ρ g - ρ g⁻¹ ∈ S)
  {p : E → G} {x : E}
  (h : DifferentiableAt ℝ (ρ ∘ p) x) (hi : DifferentiableAt ℝ (fun u ↦ ρ (p u)⁻¹) x)

include hs h hi in
theorem tangent_left (v : E) : ρ (p x)⁻¹ * fderiv ℝ (ρ ∘ p) x v ∈ S := by
  have hd := tangent_mem S (h.const_mul (ρ (p x)⁻¹)) (hi.mul_const (ρ (p x)))
    (by simp [← map_mul]) (by simp [← map_mul])
    (by intro y; simp [← map_mul])
    (by intro y; simpa [map_mul] using hs ((p x)⁻¹ * p y)) v
  rw [fderiv_const_mul h] at hd
  exact hd

include hs h hi in
theorem tangent_right (v : E) : fderiv ℝ (ρ ∘ p) x v * ρ (p x)⁻¹ ∈ S := by
  have hd := tangent_mem S (h.mul_const (ρ (p x)⁻¹)) (hi.const_mul (ρ (p x)))
    (by simp [← map_mul]) (by simp [← map_mul])
    (by intro y; simp [← map_mul])
    (by intro y; simpa [map_mul] using hs (p y * (p x)⁻¹)) v
  rw [fderiv_mul_const' h] at hd
  exact hd

end BMSZ.Analysis.Polar
