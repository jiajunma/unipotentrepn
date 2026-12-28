import CombUnipotent.Theory.SiegelSeedScale

/-! # Eliminating the unipotent block by one dilation -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C)
open Real (exp)

theorem dilate_inv (t : ℝ) : (D.dilate t)⁻¹ = D.dilate (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [D.dilate_mul,add_neg_cancel,D.dilate_zero])

theorem dilate_keeps (t : ℝ) : Keeps D.X (D.dilate t) := by
  intro x hx
  change D.scale t x ∈ D.X
  rw [D.scale_X t hx]
  exact D.X.smul_mem _ hx

theorem dilate_comm {g : C.realGroup} (hg : D.Levi g) (t : ℝ) : Commute (D.dilate t) g := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  change D.scale t (g.val v) = g.val (D.scale t v)
  simp only [scale,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,D.commute hg,
    map_add,map_smul]

theorem cancels [FiniteDimensional ℂ V] {g : C.realGroup} (hg : Keeps D.X g)
    {t : ℝ} (ht : exp (t+t) = 2) :
    D.Levi (g * D.dilate t * g⁻¹ * (D.dilate t)⁻¹ * g) := by
  refine ⟨(((hg.mul (D.dilate_keeps t)).mul hg.inv).mul (D.dilate_keeps t).inv).mul hg,?_⟩
  intro v hv
  obtain ⟨x,hx,y,hy,he⟩ := D.decompose (g.val v)
  rw [D.dilate_inv]
  change g.val (D.scale t (g.val.symm (D.scale (-t) (g.val v)))) ∈ D.Y
  have h₁ : D.scale (-t) (g.val v) =
      (exp t : ℂ) • g.val v + ((exp (-t) : ℂ) - exp t) • x := by
    rw [← he,map_add,D.scale_X _ hx,D.scale_Y _ hy,neg_neg,smul_add]
    module
  have h₂ : g.val.symm x ∈ D.X := hg.inv x hx
  have h₃ : (exp t : ℂ) * exp (-t) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  have h₄ : ((exp (-t) : ℂ) - exp t) * exp t = -1 := by
    rw [sub_mul,mul_comm (exp (-t) : ℂ),h₃,← Complex.ofReal_mul,← Real.exp_add,ht]
    norm_num
  rw [h₁,map_add,map_smul,LinearEquiv.symm_apply_apply,map_smul,map_add,map_smul,
    D.scale_Y _ hv,smul_smul,h₃,one_smul,map_smul,D.scale_X _ h₂,smul_smul,h₄,
    neg_one_smul,map_add,map_neg,LinearEquiv.apply_symm_apply,← he,add_neg_cancel_comm]
  exact hy

end Frame

end BMSZ.Theory.SiegelSeed
