import CombUnipotent.Theory.GoodIntegralOscillatorTubeAlgebra

/-! # Functions with a common denominator in a character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube

namespace Laurent
variable {K : Type} (S : Subalgebra ℂ (K → ℂ)) {χ : K → ℂ}

def algebra (hχ : χ ∈ S) : Subalgebra ℂ (K → ℂ) where
  carrier := {f | ∃ d : ℕ, χ ^ d * f ∈ S}
  mul_mem' := by
    rintro f g ⟨d,hf⟩ ⟨r,hg⟩
    refine ⟨d+r,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact S.mul_mem hf hg
  add_mem' := by
    rintro f g ⟨d,hf⟩ ⟨r,hg⟩
    refine ⟨d+r,?_⟩
    rw [mul_add,pow_add,mul_assoc,mul_assoc,mul_left_comm (χ^d) (χ^r) f]
    exact S.add_mem (S.mul_mem (S.pow_mem hχ _) hf) (S.mul_mem (S.pow_mem hχ _) hg)
  algebraMap_mem' := fun c ↦ ⟨0,by rw [pow_zero,one_mul]; exact S.algebraMap_mem c⟩

variable (hχ : χ ∈ S)

theorem base : S ≤ algebra S hχ := by
  intro f hf
  exact ⟨0,by rw [pow_zero,one_mul]; exact hf⟩

theorem powers (hn : ∀ x, χ x ≠ 0) (d : ℤ) :
    (fun x ↦ χ x ^ d) ∈ algebra S hχ := by
  cases d with
  | ofNat d =>
    exact base S hχ (show (fun x ↦ χ x ^ (Int.ofNat d)) ∈ S by
      simpa only [Pi.pow_def,zpow_natCast,Int.ofNat_eq_natCast] using S.pow_mem hχ d)
  | negSucc d =>
    refine ⟨d+1,?_⟩
    have he : χ^(d+1) * (fun x ↦ χ x ^ (Int.negSucc d)) = 1 := by
      funext x
      rw [Pi.mul_apply,Pi.pow_apply,Pi.one_apply,zpow_negSucc,
        mul_inv_cancel₀ (pow_ne_zero _ (hn x))]
    rw [he]
    exact S.one_mem

theorem substitute {ι : Type} (T : Subalgebra ℂ (K → ℂ)) {z : K → ι → ℂ}
    (hz : ∀ i, (fun k ↦ z k i) ∈ T) (p : MvPolynomial ι ℂ) :
    (fun k ↦ eval (z k) p) ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact T.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact T.add_mem hp hq
  | mul_X p j hp => simp only [map_mul,eval_X]; exact T.mul_mem hp (hz j)

end Laurent
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
