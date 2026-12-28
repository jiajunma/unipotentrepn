import CombUnipotent.Theory.GoodIntegralOscillatorOrdinary
import CombUnipotent.Theory.GoodIntegralOscillatorLadderLower

/-! # The two eigenspaces in a split Cartan chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Split
open Module Real RootDensity
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {s : Signature} (H : Polar.Seed C s)

def plane (t : ℝ) := Module.End.eigenspace (H.scale 1) (Real.exp t : ℂ)

theorem stable (t : ℝ) (x : V) (hx : x ∈ plane H t) : C.J x ∈ plane H t := by
  rw [plane,Module.End.mem_eigenspace_iff] at hx ⊢
  rw [← H.scale_real,hx,map_smulₛₗ,Complex.conj_ofReal]

theorem exchange (t : ℝ) {x : V} (hx : x ∈ plane H t) : C.L x ∈ plane H (-t) := by
  have hh := H.axis_inv 1
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at hh
  have h := congrArg (fun g : C.realGroup ↦ g.val x) hh
  change H.scale 1 (C.L (H.scale 1 x)) = C.L x at h
  rw [plane,Module.End.mem_eigenspace_iff] at hx ⊢
  rw [hx,map_smul,map_smul] at h
  rw [Real.exp_neg,Complex.ofReal_inv]
  exact (eq_inv_smul_iff₀ (by exact_mod_cast (Real.exp_pos t).ne')).mpr h

theorem null (x : V) (hx : x ∈ plane H 1) (y : V) (hy : y ∈ plane H 1) :
    C.B x y = 0 := by
  rw [plane,Module.End.mem_eigenspace_iff] at hx hy
  have he := H.scale_isometry 1 x y
  simp only [hx,hy,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add] at he
  by_contra hn
  have h : Real.exp (1+1) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact Complex.ofReal_eq_one.mp (mul_right_cancel₀ hn (he.trans (one_mul _).symm))
  exact (by norm_num : (1 : ℝ) + 1 ≠ 0) (Real.exp_injective h)

theorem opposite : (plane H 1).map C.L = plane H (-1) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact exchange H 1 hx
  intro x hx
  have h := exchange H (-1) hx
  rw [neg_neg] at h
  refine ⟨C.d • C.L x,Submodule.smul_mem _ _ h,?_⟩
  rw [map_smul,C.L_sq]
  rcases C.d_cases with hd|hd <;> simp [hd]

end Split
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
