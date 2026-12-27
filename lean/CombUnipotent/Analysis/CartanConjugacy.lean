import CombUnipotent.Analysis.CartanJacobianSectionFormula

/-!
# Hermitian identities for the compact conjugacy problem

All statements use the Hermitian form linear in its first variable.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Conjugacy

open RootDensity ClassicalSpace Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

def Symmetric (a : End ℂ V) := ∀ v w, C.h (a v) w = C.h v (a w)

theorem hsmul (r : ℂ) (x y : V) : C.h (r • x) y = r * C.h x y := by
  simp [ClassicalSpace.h]

theorem hsmul' (r : ℂ) (x y : V) : C.h x (r • y) = conj r * C.h x y := by
  simp [ClassicalSpace.h]

theorem hL (x y : V) : C.h (C.L x) (C.L y) = C.h x y := by
  rw [ClassicalSpace.h,C.comm,C.B_L]
  rfl

theorem hJ (x y : V) : C.h (C.J x) (C.J y) = conj (C.h x y) := by
  rw [ClassicalSpace.h,← C.comm,C.B_J]
  rfl

theorem hnz {x : V} (h : x ≠ 0) : C.h x x ≠ 0 := by
  intro he
  have hp := C.h_pos h
  rw [he] at hp
  exact lt_irrefl _ hp

theorem h_ext {x y : V} (h : ∀ z, C.h x z = C.h y z) : x = y := by
  by_contra hne
  have hz : C.h (x-y) (x-y) = 0 := by
    have ht := h (x-y)
    simp only [ClassicalSpace.h] at ht ⊢
    rw [map_sub,map_sub,LinearMap.sub_apply,ht,sub_self]
  exact hnz C (sub_ne_zero.mpr hne) hz

theorem L_surj : Function.Surjective C.L := by
  intro v
  exact ⟨C.d • C.L v,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩

theorem grade_sym : Symmetric C C.S := by
  intro v w
  rw [← C.H_S,C.S_sq,← C.H_S v (C.S w)]
  rw [ClassicalSpace.H,ClassicalSpace.H,C.J_S,LinearMap.BilinForm.smul_right,C.B_S]
  rw [← mul_assoc C.d,C.d_sq,one_mul]

theorem grade_lift (p : End ℂ V) (hp : ∀ v, p (C.L v) = C.L (p v)) (v : V) :
    p (C.S v) = C.S (p v) := by
  rw [C.S_apply,map_smul,hp,C.S_apply]

theorem selfadjoint {a : C.realGroup} (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹) :
    Symmetric C a.val.toLinearMap := by
  intro v w
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at ha
  have h := congrArg (fun g : C.realGroup ↦ g.val v) ha
  change a.val (C.L (a.val v)) = C.L v at h
  change C.B (C.L (a.val v)) (C.J w) = C.B (C.L v) (C.J (a.val w))
  rw [a.property.2,← h, a.property.1]

theorem inverse_eigen {a : C.realGroup} (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    {v : V} {r : ℝ} (hr : 0 < r) (hv : a.val v = (r : ℂ) • v) :
    a.val (C.L v) = (((r⁻¹ : ℝ) : ℂ)) • C.L v := by
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at ha
  have h := congrArg (fun g : C.realGroup ↦ g.val v) ha
  change a.val (C.L (a.val v)) = C.L v at h
  rw [hv,map_smul,map_smul] at h
  rw [Complex.ofReal_inv]
  exact (eq_inv_smul_iff₀ (by exact_mod_cast hr.ne')).mpr h

theorem eigen_orthogonal {a : C.realGroup} (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    {v : V} {r : ℝ} (hr : 0 < r) (hr' : r ≠ 1) (hv : a.val v = (r : ℂ) • v) :
    C.h v (C.L v) = 0 := by
  have he := selfadjoint C ha v (C.L v)
  rw [LinearEquiv.coe_toLinearMap,hv,hsmul,inverse_eigen C ha hr hv,hsmul',
    Complex.conj_ofReal] at he
  by_contra hn
  have h := Complex.ofReal_injective (mul_right_cancel₀ hn he)
  have he' : r * r = 1 := by
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hr.ne'
  rcases mul_self_eq_one_iff.mp he' with h'|h'
  · exact hr' h'
  · linarith

section Adjoint

variable [FiniteDimensional ℂ V]

def adj (p : End ℂ V) : End ℂ V :=
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  LinearMap.adjoint p

theorem adj_left (p : End ℂ V) (x y : V) : C.h (adj C p x) y = C.h x (p y) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  exact LinearMap.adjoint_inner_right p y x

theorem adj_right (p : End ℂ V) (x y : V) : C.h x (adj C p y) = C.h (p x) y := by
  rw [← C.h_conj,adj_left,C.h_conj]

theorem adj_intertwines {A D p : End ℂ V} (ha : Symmetric C A) (hb : Symmetric C D)
    (h : ∀ v, p (A v) = D (p v)) (v : V) :
    adj C p (D v) = A (adj C p v) := by
  apply h_ext C
  intro z
  rw [adj_left,hb,ha,adj_left,h]

theorem adj_J {p : End ℂ V} (h : ∀ v, p (C.J v) = C.J (p v)) (v : V) :
    adj C p (C.J v) = C.J (adj C p v) := by
  apply h_ext C
  intro z
  obtain ⟨w,rfl⟩ := C.J_surjective z
  rw [adj_left,h,hJ,hJ,adj_left]

theorem adj_L {p : End ℂ V} (h : ∀ v, p (C.L v) = C.L (p v)) (v : V) :
    adj C p (C.L v) = C.L (adj C p v) := by
  apply h_ext C
  intro z
  obtain ⟨w,rfl⟩ := L_surj C z
  rw [adj_left,h,hL,hL,adj_left]

end Adjoint

end BMSZ.Analysis.Polar.Conjugacy
