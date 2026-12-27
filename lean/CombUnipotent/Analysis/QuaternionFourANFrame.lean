import CombUnipotent.Analysis.QuaternionFourHCBound
import CombUnipotent.Analysis.SphericalVectorIwasawa

/-! # Isotropic quaternionic two-frames and compact reduction -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Hermitian
open Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Datum X}
    (H : Hermitian A)

theorem orth_components {x z : X} (h : H.h x z = 0) (hJ : H.h x (A.J z) = 0) :
    H.h (first A x) z = 0 ∧ H.h (second A x) z = 0 := by
  simp only [first,second,H.left_sub,H.left_add,H.left,H.skew,h,hJ,neg_zero,QMat.mul_zero,
    add_zero,sub_zero,and_self]

theorem transitive_fix [FiniteDimensional ℝ X] {x y z : X}
    (hx : A.dot x x = 1) (hy : A.dot y y = 1)
    (hn : H.h x (A.J x) = 0) (hn' : H.h y (A.J y) = 0)
    (h₁ : H.h x z = 0) (h₂ : H.h x (A.J z) = 0)
    (h₃ : H.h y z = 0) (h₄ : H.h y (A.J z) = 0) :
    ∃ k : A.K, k.val x = y ∧ k.val z = z := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := H.orthogonal x hx hn
  obtain ⟨hy₁,hy₂,hy₃⟩ := H.orthogonal y hy hn'
  obtain ⟨ha,hb⟩ := H.orth_components h₁ h₂
  obtain ⟨hc,hd⟩ := H.orth_components h₃ h₄
  obtain ⟨u,hu,hu'⟩ := H.move_plus _ _ (H.first_plus x) (H.first_plus y) (hx₁.trans hy₁.symm)
  have huz := hu' z ha hc
  have hs : Plus A (u.val (second A x)) := by
    rw [Plus,← A.compact_J,← A.comm,H.second_plus]
  obtain ⟨v,hv,hfix⟩ := H.move_plus _ _ hs (H.second_plus y)
    ((H.compact ..).trans (hx₂.trans hy₂.symm))
  have hvz : v.val z = z := hfix z (by rw [← huz,H.compact,hb]) hd
  have hz : v.val (first A y) = first A y := by
    apply hfix
    · rw [← hu,H.compact,H.flip (first A x),hx₃,QMat.adj_zero]
    · rw [H.flip (first A y),hy₃,QMat.adj_zero]
  let k := v*u
  have hf : k.val (first A x) = first A y := (congrArg v.val hu).trans hz
  have hg : k.val (second A x) = second A y := hv
  have he := congrArg k.val (H.recover x)
  change k.val.val.1 (_ - _) = k.val.val.1 (_ + _) at he
  rw [map_sub,map_add] at he
  change k.val (first A x) - k.val (A.R jj (second A x)) = k.val x + k.val x at he
  rw [A.comm,hf,hg,H.recover] at he
  refine ⟨k,?_,(congrArg v.val huz).trans hvz⟩
  have h := congrArg (fun z ↦ (2:ℝ)⁻¹ • z) he.symm
  simpa only [← two_smul ℝ,smul_smul,inv_mul_cancel₀ (two_ne_zero (α := ℝ)),one_smul] using h

theorem scale_left (x y : X) (t : ℝ) : H.h (t • x) y = t • H.h x y := by
  rw [H.flip y,H.smul,adj_smul,H.flip y x]

theorem normal {x : X} (hn : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ A.dot (r • x) (r • x) = 1 := by
  have hp := A.pos x hn
  exact ⟨(√(A.dot x x))⁻¹,by positivity,by
    rw [A.dot_smul,inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']⟩

theorem reduce_pair [FiniteDimensional ℝ X] {x y : X}
    (hx : A.dot x x = 1) (hy : A.dot y y = 1)
    (hn : H.h x (A.J x) = 0) (hn' : H.h y (A.J y) = 0)
    (he : H.h y x = 0) (he' : H.h y (A.J x) = 0) (g : A.G) :
    ∃ (k : A.K) (r s : ℝ) (q : Quat), 0 < r ∧ 0 < s ∧
      (k.val*g) x = r • x ∧ (k.val*g) y = A.R q x + s • y := by
  have h₁ : g x ≠ 0 := by
    intro h
    have e := A.injective g (h.trans (A.zero_apply g).symm)
    rw [e,map_zero] at hx
    exact zero_ne_one hx
  obtain ⟨q,hq⟩ := H.perpendicular h₁ (g y)
  let z := y + A.R q x
  have hz : z ≠ 0 := by
    intro h
    have e : H.h y z = e := by
      rw [show z = _ from rfl,H.add,H.right,he,QMat.zero_mul,add_zero,H.self,hy,QMat.center_eq,
        one_smul]
    rw [h,H.zero] at e
    exact (zero_ne_one (α := ℂ)) (congrArg Prod.fst e)
  have hg : g z = g y + A.R q (g x) := by rw [show z = _ from rfl,A.add_apply,A.comm]
  have hv : H.h z (A.J x) = 0 := by rw [show z = _ from rfl,H.left_add,H.left,he',hn,
    QMat.mul_zero,add_zero]
  have hv' : H.h z (A.J z) = 0 := by
    have e : H.h x (A.J y) = 0 := by rw [← neg_eq_zero,← H.skew,H.flip y,he',QMat.adj_zero]
    rw [show A.J z = _ from map_add A.J y (A.R q x),H.add,H.R_J,H.right,hv,QMat.zero_mul,
      add_zero,show z = _ from rfl,H.left_add,H.left,e,hn',QMat.mul_zero,add_zero]
  obtain ⟨r,hr,hr'⟩ := normal h₁
  obtain ⟨s,hs,hs'⟩ := normal (A := A) (x := g z)
    (fun h ↦ hz (A.injective g (h.trans (A.zero_apply g).symm)))
  obtain ⟨u,hu⟩ := H.transitive _ x hr' hx
    (H.scale_null _ ((H.invariance g x x).trans hn) _) hn
  have h₃ : H.h (u.val (s • g z)) x = 0 := by
    rw [← hu,H.compact,H.scale_left,H.smul,H.flip (g x),hg,hq,QMat.adj_zero,smul_zero,smul_zero]
  have h₄ : H.h (u.val (s • g z)) (A.J x) = 0 := by
    rw [← hu,← A.compact_J,H.compact,H.scale_left,map_smul,H.smul,H.invariance,hv,
      smul_zero,smul_zero]
  have h₅ : H.h (u.val (s • g z)) (A.J (u.val (s • g z))) = 0 :=
    (H.invariance u.val _ _).trans (H.scale_null _ ((H.invariance g z z).trans hv') _)
  obtain ⟨v,hv₁,hv₂⟩ := H.transitive_fix
    (((A.mem_K _).mp u.property _ _).trans hs') hy h₅ hn' h₃ h₄ he he'
  let k := v * u
  have hx' : (k.val*g) x = r⁻¹ • x := by
    have hh : k.val (r • g x) = x := (congrArg v.val hu).trans hv₂
    rw [A.smul_apply] at hh
    rw [A.mul_apply]
    conv_rhs => rw [← hh,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hy' : (k.val*g) z = s⁻¹ • y := by
    have hh : k.val (s • g z) = y := hv₁
    rw [A.smul_apply] at hh
    rw [A.mul_apply,← hh,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  refine ⟨k,r⁻¹,s⁻¹,-(r⁻¹ • q),by positivity,by positivity,hx',?_⟩
  rw [show z = _ from rfl,A.add_apply,A.comm,hx',map_smul] at hy'
  rw [H.R_neg,H.R_scale,← hy']
  abel

end BMSZ.Analysis.Principal.Model.Witt.Hermitian
