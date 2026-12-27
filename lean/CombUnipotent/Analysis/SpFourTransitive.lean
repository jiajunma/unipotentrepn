import CombUnipotent.Analysis.SpFourRotation

/-! # Compact transitivity and singular pairs for the hyperbolic involution -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real
open Witt.Hermitian (ii)
open QFour (spaceForm)

theorem orthogonal (x y : Space) :
    spaceForm.h (x + J x) (y - J y) = 0 := by
  have h₁ : spaceForm.h (J x) (J y) = spaceForm.h x y := J_form _ _
  have h₂ : spaceForm.h x (J y) = spaceForm.h (J x) y := J_orth _ _
  rw [spaceForm.left_add,spaceForm.sub,spaceForm.sub,h₁,h₂]
  abel

theorem norms (x : Space) (hx : datum.dot x x = 1) (hn : datum.dot x (J x) = 0) :
    spaceForm.h (x + J x) (x + J x) = center 2 ∧
    spaceForm.h (x - J x) (x - J x) = center 2 := by
  rw [spaceForm.self,spaceForm.self]
  change center (datum.dot _ _) = _ ∧ center (datum.dot _ _) = _
  have hj : datum.dot (J x) (J x) = datum.dot x x := J_iso _ _
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,hj,datum.symm (J x) x,hx,hn]
  norm_num

theorem plus (x : Space) : J (x + J x) = (1:ℝ) • (x + J x) := by
  rw [one_smul,add_comm x]
  change Jmap (J x + x) = _
  rw [map_add]
  exact add_comm _ _

theorem minus (x : Space) : J (x - J x) = (-1:ℝ) • (x - J x) := by
  change Jmap (x-J x) = _
  rw [map_sub,neg_one_smul,neg_sub]
  rfl

theorem transitive (x y : Space) (hx : datum.dot x x = 1) (hy : datum.dot y y = 1)
    (hn : datum.dot x (J x) = 0) (hn' : datum.dot y (J y) = 0) :
    ∃ k : K, act k.val x = y := by
  obtain ⟨h₁,h₂⟩ := norms x hx hn
  obtain ⟨h₃,h₄⟩ := norms y hy hn'
  obtain ⟨k,hk,hk'⟩ := rotate _ _ (plus x) (plus y) (h₁.trans h₃.symm)
  obtain ⟨l,hl,hl'⟩ := rotate _ _ (minus x) (minus y) (h₂.trans h₄.symm)
  have h0 (u v : Space) : spaceForm.h (u - J u) (v + J v) = 0 := by
    rw [spaceForm.flip (v + J v),orthogonal,QMat.adj_zero]
  refine ⟨l*k,?_⟩
  have hp : act (l*k).val (x+J x) = y+J y := by
    rw [Subgroup.coe_mul,act_mul,hk,hl' _ (h0 x y) (h0 y y)]
  have hm : act (l*k).val (x-J x) = y-J y := by
    rw [Subgroup.coe_mul,act_mul,hk' _ (orthogonal x x) (orthogonal y x),hl]
  have he := congrArg₂ (·+·) hp hm
  rw [← map_add,add_add_sub_cancel,add_add_sub_cancel,← two_smul ℝ,← two_smul ℝ,map_smul] at he
  exact smul_right_injective (M := Space) (by norm_num : (2:ℝ) ≠ 0) he

theorem partner (g : G) (x : Space) (t : ℝ)
    (h : ∀ y, datum.dot (g x) (g y) = (exp t)^2 * datum.dot x y) :
    g (J x) = exp (-2*t) • J (g x) := by
  have he := datum.singular_J g x t h
  change g (datum.R ii (J x)) = exp (-2*t) • datum.R ii (J (g x)) at he
  rw [datum.comm,← map_smul] at he
  have h' := congrArg (right ii) he
  change right ii (right ii _) = right ii (right ii _) at h'
  rwa [right_sq,right_sq,neg_inj] at h'

theorem null (g : G) (x : Space) (t : ℝ) (ht : 0 < t)
    (h : ∀ y, datum.dot (g x) (g y) = (exp t)^2 * datum.dot x y) :
    datum.dot x (J x) = 0 := by
  have he : datum.dot (g x) (J (g x)) = datum.dot x (J x) := preserves g x x
  have hm := h (J x)
  rw [partner g x t h,map_smul,smul_eq_mul,he] at hm
  have hn : exp (-2*t) ≠ (exp t)^2 := by
    rw [pow_two,← exp_add]
    exact (exp_lt_exp.mpr (by linarith)).ne
  exact (mul_eq_mul_right_iff.mp hm).resolve_left hn

theorem normalize_pair (g : G) (e x : Space) (t : ℝ) (ht : 0 < t)
    (he : datum.dot e e = 1) (hn : datum.dot e (J e) = 0)
    (hx : datum.dot x x = 1) (h : ∀ y, datum.dot (g x) (g y) = (exp t)^2 * datum.dot x y) :
    ∃ k l : K, (k.val * g * l.val) e = exp t • e ∧
      (k.val * g * l.val) (J e) = exp (-t) • J e := by
  have hn₁ := null g x t ht h
  have hn₂ : datum.dot (g x) (J (g x)) = 0 := (preserves g x x).trans hn₁
  have hs : datum.dot (exp (-t) • g x) (exp (-t) • g x) = 1 := by
    rw [datum.dot_smul,h,hx,mul_one,exp_neg,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (exp_pos t).ne')]
  obtain ⟨l,hl⟩ := transitive e x he hx hn hn₁
  obtain ⟨k,hk⟩ := transitive _ e hs he (by
    change datum.dot _ (Jmap _) = 0
    rw [map_smul,map_smul,map_smul,LinearMap.smul_apply]
    change _ * (_ * datum.dot (g x) (J (g x))) = 0
    rw [hn₂,mul_zero,mul_zero]) hn
  have hk' : act k.val (g x) = exp t • e := by
    rw [← hk,map_smul,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]
  refine ⟨k,l,?_,?_⟩
  · change act k.val (g (act l.val e)) = _
    rw [hl,hk']
  · change act k.val (g (act l.val (J e))) = _
    rw [commute_J,hl,partner g x t h,map_smul,commute_J,hk']
    change exp (-2*t) • Jmap (exp t • e) = _
    rw [map_smul,smul_smul,← exp_add,show -2*t+t = -t by ring]
    rfl

end BMSZ.Analysis.Principal.Model.SpFour
