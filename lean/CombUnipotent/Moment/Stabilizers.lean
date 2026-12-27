import CombUnipotent.Moment.Orbit
import Mathlib.Algebra.Exact.Basic

/-! # Stabilizers and the two arrows of the exact sequence of Lemma 4.3 -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable (m : Mode)

def central (e : Module.End ℂ V) := m.group C ⊓ centralizing e

theorem central_iff (a : V ≃ₗ[ℂ] V) (e : Module.End ℂ V) :
    a ∈ m.central C e ↔ a ∈ m.group C ∧ a.conj e = e := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,LinearMap.ext fun x ↦ ?_⟩
    rw [LinearEquiv.conj_apply_apply,← h,a.apply_symm_apply]
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun x ↦ ?_⟩
    have hh := LinearMap.congr_fun h (a x)
    rw [LinearEquiv.conj_apply_apply,a.symm_apply_apply] at hh
    exact hh.symm

def stabilizer (f : V →ₗ[ℂ] W) : Subgroup ((V ≃ₗ[ℂ] V) × (W ≃ₗ[ℂ] W)) where
  carrier := {z | z.1 ∈ m.group C ∧ z.2 ∈ m.group D ∧ howeAction z f = f}
  one_mem' := ⟨(m.group C).one_mem,(m.group D).one_mem,rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,hb,h⟩ ⟨ka,kb,k⟩
    refine ⟨(m.group C).mul_mem ha ka,(m.group D).mul_mem hb kb,?_⟩
    rw [map_mul,mul_apply_eq_comp,k,h]
  inv_mem' := by
    rintro a ⟨ha,hb,h⟩
    refine ⟨(m.group C).inv_mem ha,(m.group D).inv_mem hb,?_⟩
    apply (howeAction a).injective
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,h]
    rfl

def right (f : V →ₗ[ℂ] W) :=
  (m.stabilizer C D f).comap (MonoidHom.inr _ _)

theorem right_iff (f : V →ₗ[ℂ] W) (b : W ≃ₗ[ℂ] W) :
    b ∈ m.right C D f ↔ b ∈ m.group D ∧ ∀ x, b (f x) = f x :=
  ⟨fun h ↦ ⟨h.2.1,LinearMap.congr_fun h.2.2⟩,
    fun h ↦ ⟨(m.group C).one_mem,h.1,LinearMap.ext h.2⟩⟩

def includeRight (f : V →ₗ[ℂ] W) :
    m.right C D f →* m.stabilizer C D f where
  toFun b := ⟨(1,b.val),b.prop⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm rfl)

theorem include_injective (f : V →ₗ[ℂ] W) : Function.Injective (m.includeRight C D f) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.val.2) h)

variable [FiniteDimensional ℂ V]

def project (f : V →ₗ[ℂ] W) :
    m.stabilizer C D f →* m.central C (C.momentLeft D f) where
  toFun z := ⟨z.val.1,(m.central_iff C _ _).mpr ⟨z.prop.1,
    (C.momentLeft_howeAction D (m.subgroup C z.prop.1)
      (m.subgroup D z.prop.2.1) f).symm.trans (congrArg (C.momentLeft D) z.prop.2.2)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kernel (f : V →ₗ[ℂ] W) :
    Function.MulExact (m.includeRight C D f) (m.project C D f) := by
  rintro ⟨⟨a,b⟩,h⟩
  constructor
  · intro h₁
    have ha : a = 1 := congrArg Subtype.val h₁
    subst a
    exact ⟨⟨b,h⟩,rfl⟩
  · rintro ⟨b,hb⟩
    rw [← hb]
    rfl

theorem onto [FiniteDimensional ℂ W] (hd : C.IsHoweDual D)
    {f : V →ₗ[ℂ] W} (hp : f ∈ m.domain C D)
    (hn : (D.B.restrict (range f)).Nondegenerate) : Function.Surjective (m.project C D f) := by
  rintro ⟨a,ha⟩
  obtain ⟨ha,he⟩ := (m.central_iff C _ _).mp ha
  obtain ⟨b,hb,h⟩ := m.lift C D hd ha
    (show m.Fibre C D (C.momentLeft D f) f from ⟨hp,rfl,hn⟩) ⟨hp,he.symm,hn⟩
  exact ⟨⟨(a,b),ha,hb,h⟩,rfl⟩

theorem short_exact [FiniteDimensional ℂ W] (hd : C.IsHoweDual D)
    {f : V →ₗ[ℂ] W} (hp : f ∈ m.domain C D)
    (hn : (D.B.restrict (range f)).Nondegenerate) :
    Function.Injective (m.includeRight C D f) ∧
      Function.MulExact (m.includeRight C D f) (m.project C D f) ∧
      Function.Surjective (m.project C D f) :=
  ⟨m.include_injective C D f,m.kernel C D f,m.onto C D hd hp hn⟩

end Mode

end BMSZ.Moment
