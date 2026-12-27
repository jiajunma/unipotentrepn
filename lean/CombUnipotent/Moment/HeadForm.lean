import CombUnipotent.Moment.Heads

/-! # The primitive pairing on a homogeneous set of string heads -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

namespace Homogeneous

variable {C : ClassicalSpace V} {T : Module.End ℂ V} {n : ℕ} {P : Submodule ℂ V}
  (h : Homogeneous C T n P)

def involution : Module.End ℂ P :=
  (-1 : ℂ)^n • C.S.restrict (fun {x} hx ↦ h.stable x hx)

theorem involution_apply (x : P) :
    (h.involution x).val = (-1 : ℂ)^n • C.S x.val := rfl

theorem involution_sq (x : P) : h.involution (h.involution x) = x := by
  apply Subtype.ext
  rw [involution_apply,involution_apply,map_smul,C.S_sq,smul_smul,StringSpace.signs,one_smul]

theorem intertwine (x : P) : (T^n) (h.involution x).val = C.S ((T^n) x.val) := by
  rw [involution_apply,map_smul,anti_pow C h.odd,smul_smul,StringSpace.signs,one_smul]

def pairing (C : ClassicalSpace V) (T : Module.End ℂ V) (n : ℕ) (P : Submodule ℂ V) :
    LinearMap.BilinForm ℂ P := LinearMap.BilinForm.restrict (C.B ∘ₗ (T^n)) P

theorem pairing_apply (x y : P) : pairing C T n P x y = C.B ((T^n) x.val) y.val := rfl

include h in
theorem symmetry (x y : P) :
    pairing C T n P y x = C.ε * (-1)^n * pairing C T n P x y := by
  rw [pairing_apply,pairing_apply,skew_pow h.odd.1,C.B_swap _ y.val]
  ring

theorem multiplier (x y : P) :
    pairing C T n P (h.involution x) (h.involution y) =
      C.d * (-1)^n * pairing C T n P x y := by
  rw [pairing_apply,pairing_apply,intertwine,involution_apply,LinearMap.BilinForm.smul_right,C.B_S]
  ring

variable [FiniteDimensional ℂ V]
include h

theorem radical {x : V} (hx : x ∈ ker (T^(n+1))) :
    x ∈ Jordan.lower T n ↔ ∀ y ∈ ker (T^(n+1)), C.B ((T^n) x) y = 0 := by
  have hh : (T^n) x ∈ ker T := by
    rw [mem_ker,← mul_apply_eq_comp,← pow_succ']
    exact hx
  change (T^n) x ∈ ker T ⊓ range (T^(n+1)) ↔ _
  rw [Submodule.mem_inf,and_iff_right hh,← orthogonal_ker_pow h.odd.1,
    LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun p y hy ↦ reflexive C _ _ (p y hy),fun p y hy ↦ reflexive C _ _ (p y hy)⟩

theorem nondegenerate : (pairing C T n P).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply Subtype.ext
  apply Submodule.disjoint_def.mp h.basis.disjoint _ _ x.prop
  apply (h.radical (h.basis.le x.prop)).mpr
  intro y hy
  rw [← h.basis.cover] at hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  have hz := (h.radical (Jordan.lower_le T n ha)).mp ha x.val (h.basis.le x.prop)
  rw [skew_pow h.odd.1] at hz
  have he : C.B ((T^n) x.val) a = 0 :=
    reflexive C _ _ ((mul_eq_zero.mp hz).resolve_left (by simp))
  rw [map_add,he,zero_add]
  exact hx ⟨b,hb⟩

def space : Space (C.ε * (-1)^n) (C.d * (-1)^n) P :=
  ⟨pairing C T n P,h.involution,h.nondegenerate,h.symmetry,h.involution_sq,h.multiplier⟩

end Homogeneous

end Signed

end BMSZ.Moment
