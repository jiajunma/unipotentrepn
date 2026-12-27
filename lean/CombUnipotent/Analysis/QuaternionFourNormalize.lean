import CombUnipotent.Analysis.QuaternionFourUnitary
import CombUnipotent.Analysis.PrincipalWittSingular

/-! # Moving both singular vectors to one fixed isotropic line -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Hermitian
open Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Datum X} (H : Hermitian A)

omit [FiniteDimensional ℝ X] in
theorem scale_null (x : X) (h : H.h x (A.J x) = 0) (c : ℝ) :
    H.h (c • x) (A.J (c • x)) = 0 := by
  rw [map_smul,H.smul,H.flip (A.J x),H.smul,H.flip x,h,QMat.adj_zero,
    smul_zero,QMat.adj_zero,smul_zero]

theorem normalize_pair (g : A.G) (e x : X) (t : ℝ) (ht : 0 < t)
    (he : A.dot e e = 1) (hn : H.h e (A.J e) = 0) (hx : A.dot x x = 1)
    (h : ∀ y, A.dot (g x) (g y) = (exp t)^2 * A.dot x y) :
    ∃ k l : A.K, (k.val * g * l.val) e = exp t • e ∧
      (k.val * g * l.val) (A.J e) = exp (-t) • A.J e := by
  have hn₁ := H.null _ _ (A.singular_null g x t ht h H.R_J)
  have hn₂ : H.h (g x) (A.J (g x)) = 0 := (H.invariance g x x).trans hn₁
  have hs : A.dot (exp (-t) • g x) (exp (-t) • g x) = 1 := by
    rw [A.dot_smul,h,hx,mul_one,exp_neg,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (exp_pos t).ne')]
  obtain ⟨l,hl⟩ := H.transitive e x he hx hn hn₁
  obtain ⟨k,hk⟩ := H.transitive _ e hs he (H.scale_null _ hn₂ _) hn
  have hk' : k.val (g x) = exp t • e := by
    rw [← hk,A.smul_apply,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]
  refine ⟨k,l,?_,?_⟩
  · rw [A.mul_apply,A.mul_apply,hl,hk']
  · rw [A.mul_apply,A.mul_apply,A.compact_J,hl,A.singular_J g x t h,A.smul_apply,
      A.compact_J,hk',map_smul,smul_smul,← exp_add,show -2*t+t = -t by ring]

end BMSZ.Analysis.Principal.Model.Witt.Hermitian
