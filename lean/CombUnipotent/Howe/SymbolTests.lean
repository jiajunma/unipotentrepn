import CombUnipotent.Howe.SymbolAdjoint
import CombUnipotent.Annihilator.WordPolarization

/-! # Homogeneous polynomials obtained by testing a fixed central element -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace LieData
variable {D : LieData} (z : Subalgebra.center ℂ D.U) (d : ℕ)

def killedSymbols : Submodule ℂ (D.L → ℂ) where
  carrier := {q | ∃ t : Dual ℂ D.U, D.ShortTest t d ∧ t z.val = 0 ∧
    ∀ x, t (D.gen x ^ d) = q x}
  zero_mem' := ⟨0, fun _ _ ↦ rfl,rfl,fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨u,hu,hz,h⟩ ⟨v,hv,hw,e⟩
    refine ⟨u+v,fun l hl ↦ ?_,?_,fun x ↦ ?_⟩
    · rw [LinearMap.add_apply,hu l hl,hv l hl,zero_add]
    · rw [LinearMap.add_apply,hz,hw,zero_add]
    rw [LinearMap.add_apply,h,e,Pi.add_apply]
  smul_mem' := by
    rintro c f ⟨u,hu,hz,h⟩
    refine ⟨c • u,fun l hl ↦ ?_,?_,fun x ↦ ?_⟩
    · rw [LinearMap.smul_apply,hu l hl,smul_zero]
    · rw [LinearMap.smul_apply,hz,smul_zero]
    rw [LinearMap.smul_apply,h,Pi.smul_apply]

theorem killedSymbols_deriv {p q : D.L → ℂ} (hp : p ∈ D.killedSymbols z d)
    (y : D.L) (h : ∀ x, HasDerivAt (fun a : ℂ ↦ p (x + a • ⁅y,x⁆)) (q x) 0) :
    q ∈ D.killedSymbols z d := by
  obtain ⟨t,ht,hz,e⟩ := hp
  refine ⟨D.bracketTest t y,ht.bracket y,?_,fun x ↦ ?_⟩
  · rw [bracketTest_apply,Subalgebra.mem_center_iff.mp z.prop,sub_self,map_zero]
  have hu := D.bracket_power t x y d
  simp_rw [e] at hu
  exact hu.unique (h x)

theorem dual_deriv (f : Dual ℂ D.L) (x y : D.L) :
    HasDerivAt (fun a : ℂ ↦ f (x + a • ⁅y,x⁆)) (f ⁅y,x⁆) 0 := by
  simp only [map_add,map_smul,smul_eq_mul]
  simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (f ⁅y,x⁆)).const_add (f x)

/-- The product rule on two powers. -/
theorem killedSymbols_powers (f g : Dual ℂ D.L) (k n : ℕ) (y : D.L)
    (h : (⇑f : D.L → ℂ)^k * (⇑g : D.L → ℂ)^(n+1) ∈ D.killedSymbols z d) :
    (k:ℂ) • ((⇑f : D.L → ℂ)^(k-1) * ⇑(f.comp (ad ℂ D.L y)) * (⇑g : D.L → ℂ)^(n+1)) +
      ((n+1:ℕ):ℂ) • ((⇑f : D.L → ℂ)^k * ((⇑g : D.L → ℂ)^n * ⇑(g.comp (ad ℂ D.L y)))) ∈
        D.killedSymbols z d := by
  apply D.killedSymbols_deriv z d h y
  intro x
  have hu := ((D.dual_deriv f x y).pow k).mul ((D.dual_deriv g x y).pow (n+1))
  simp only [Pi.pow_apply,zero_smul,add_zero,Nat.add_sub_cancel] at hu
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,
    LinearMap.comp_apply,ad_apply]
  convert hu using 1
  ring

end LieData
end BMSZ.Counting.Continuation.AV
