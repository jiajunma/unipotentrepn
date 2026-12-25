import CombUnipotent.Orbit.DoubleLevel

/-!
# Real centralizing reflections

The orthogonal reflection negates a real anisotropic line. In the
symplectic case negate the plane spanned by t and Xt instead.
-/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {X : Module.End ℂ V} {E : Submodule ℂ V} {t : V}

theorem centralizing_involution {R : Module.End ℂ V} (hi : Function.Involutive R)
    (hb : ∀ v w, C.B (R v) w = C.B v (R w)) (hj : C.IsReal R)
    (hx : ∀ v, X (R v) = R (X v)) :
    LinearEquiv.ofInvolutive R hi ∈ realCentralizer C X :=
  ⟨⟨fun v w ↦ (hb v (R w)).trans (by rw [hi]),hj⟩,hx⟩

theorem against_fixed (ht : C.J t = t) (v : V) :
    C.B (C.J v) t = conj (C.B v t) := by rw [← C.B_J,ht]

def lineReflection (C : ClassicalSpace V) (t : V) : Module.End ℂ V where
  toFun y := y - (2 * C.B y t / C.B t t) • t
  map_add' := by
    intro x y
    rw [map_add,LinearMap.add_apply,mul_add,add_div,add_smul]
    abel
  map_smul' := by
    intro c y
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]
    congr 2
    ring

theorem lineReflection_apply (C : ClassicalSpace V) (t y : V) :
    lineReflection C t y = y - (2 * C.B y t / C.B t t) • t := rfl

theorem line_involution (hn : C.B t t ≠ 0) : Function.Involutive (lineReflection C t) := by
  intro v
  have he : C.B (lineReflection C t v) t = -C.B v t := by
    rw [lineReflection_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ hn]
    ring
  rw [lineReflection_apply,he,lineReflection_apply,mul_neg,neg_div,neg_smul,sub_neg_eq_add,
    sub_add_cancel]

theorem line_centralizes (hs : C.ε = 1) (hx : X ∈ C.g)
    (ht : X t = 0) (hj : C.J t = t) (hn : C.B t t ≠ 0) :
    LinearEquiv.ofInvolutive (lineReflection C t) (line_involution hn) ∈ realCentralizer C X := by
  apply centralizing_involution
  · intro v w
    simp only [lineReflection_apply,map_sub,LinearMap.sub_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
    rw [C.B_swap w t,hs,one_mul]
    ring
  · intro v
    have hq : conj (C.B t t) = C.B t t := by rw [← C.B_J,hj]
    rw [lineReflection_apply,map_sub,map_smulₛₗ,map_div₀,map_mul,map_ofNat,hq,hj,
      lineReflection_apply,against_fixed hj]
  · intro v
    have hv := hx v t
    rw [ht,map_zero,add_zero] at hv
    simp only [lineReflection_apply,map_sub,map_smul,ht,hv,mul_zero,zero_div,smul_zero,zero_smul]

theorem DoubleLevel.index_two_orthogonal [FiniteDimensional ℂ V] (h : DoubleLevel C X E 0)
    (hs : C.ε = 1) : orbitIndex C X E = 2 := by
  obtain ⟨x,t,hx,ht,hjt,hxt,hn⟩ := h.reflecting_vector
  exact h.index_two_of_reflection hx ht hxt hn (line_centralizes hs h.skew
    (show X t = 0 from ht.1) hjt hn) (fun _ _ ↦ rfl)

/-- Negative identity on the nondegenerate alternating plane ⟨u,t⟩. -/
def planeReflection (C : ClassicalSpace V) (u t : V) : Module.End ℂ V where
  toFun y := y - (2 * C.B y t / C.B u t) • u + (2 * C.B y u / C.B u t) • t
  map_add' := by
    intro x y
    simp only [map_add,LinearMap.add_apply,mul_add,add_div,add_smul]
    abel
  map_smul' := by
    intro c y
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_add,smul_smul]
    have he (z : ℂ) : 2 * (c * z) / C.B u t = c * (2 * z / C.B u t) := by ring
    rw [he,he]

theorem planeReflection_apply (C : ClassicalSpace V) (u t y : V) :
    planeReflection C u t y =
      y - (2 * C.B y t / C.B u t) • u + (2 * C.B y u / C.B u t) • t := rfl

theorem skew_self (hs : C.ε = -1) (v : V) : C.B v v = 0 := by
  have he := C.B_swap v v
  rw [hs,neg_one_mul] at he
  exact neg_eq_self.mp he.symm

variable {u : V}

theorem plane_involution (hs : C.ε = -1) (hn : C.B u t ≠ 0) :
    Function.Involutive (planeReflection C u t) := by
  intro v
  have ht : C.B (planeReflection C u t v) t = -C.B v t := by
    simp only [planeReflection_apply,map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul,skew_self hs,mul_zero,div_mul_cancel₀ _ hn]
    ring
  have hu : C.B (planeReflection C u t v) u = -C.B v u := by
    simp only [planeReflection_apply,map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul,skew_self hs,mul_zero]
    rw [C.B_swap u t,hs,neg_one_mul,mul_neg,div_mul_cancel₀ _ hn]
    ring
  rw [planeReflection_apply,ht,hu,planeReflection_apply]
  simp only [mul_neg,neg_div,neg_smul]
  abel

theorem plane_centralizes (hs : C.ε = -1) (hx : X ∈ C.g) (hr : C.IsReal X)
    (ht : X (X t) = 0) (hj : C.J t = t) (hn : C.B (X t) t ≠ 0) :
    LinearEquiv.ofInvolutive (planeReflection C (X t) t) (plane_involution hs hn) ∈
      realCentralizer C X := by
  apply centralizing_involution
  · intro v w
    simp only [planeReflection_apply,map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [C.B_swap w (X t),C.B_swap w t,hs]
    ring
  · intro v
    have hu : C.J (X t) = X t := by rw [hr,hj]
    have hq : conj (C.B (X t) t) = C.B (X t) t := by rw [← C.B_J,hj,hu]
    simp only [planeReflection_apply,map_add,map_sub,map_smulₛₗ,map_div₀,map_mul,map_ofNat,
      hq,hj,hu,against_fixed hj,against_fixed hu]
  · intro v
    have hv := hx v (X t)
    rw [ht,map_zero,add_zero] at hv
    simp only [planeReflection_apply,map_add,map_sub,map_smul,ht,hv,smul_zero,sub_zero,
      mul_zero,zero_div,zero_smul,add_zero,eq_neg_of_add_eq_zero_left (hx v t),
      mul_neg,neg_div,neg_smul,sub_neg_eq_add]

theorem DoubleLevel.index_two_symplectic [FiniteDimensional ℂ V] (h : DoubleLevel C X E 1)
    (hs : C.ε = -1) : orbitIndex C X E = 2 := by
  obtain ⟨x,t,hx,ht,hjt,hxt,hn⟩ := h.reflecting_vector
  simp only [pow_one] at hx ht hxt hn
  refine h.index_two_of_reflection (x := x) (t := t) (by rwa [pow_one]) (by rwa [pow_one])
    (by rwa [pow_one]) (by rwa [pow_one]) (plane_centralizes hs h.skew h.real
      (show X (X t) = 0 from ht.1) hjt hn) ?_
  intro v hv
  have hz := h.skew v (X t)
  rw [show X (X t) = 0 from ht.1,map_zero,add_zero] at hz
  rw [pow_one]
  change planeReflection C (X t) t (X v) = _
  rw [planeReflection_apply,hz,mul_zero,zero_div,zero_smul,add_zero]

end BMSZ.Orbit
