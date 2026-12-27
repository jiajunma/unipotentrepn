import CombUnipotent.Cayley.Components
import CombUnipotent.Cayley.Labels
import CombUnipotent.Orbit.ClassCycles

/-! # Transport of the actual Hom spaces and simultaneous normal form -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}

section
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  {r : Normal D} {e : V ≃ₗ[ℂ] W}

def Respects (t : Normal C) (r : Normal D) (e : V ≃ₗ[ℂ] W) : Prop :=
  ∀ a x, r.hom a (e x) = e (t.hom a x)

theorem Respects.symm (h : Respects t r e) : Respects r t e.symm := by
  intro a x
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,← h,LinearEquiv.apply_symm_apply]

def post (h : Respects t r e) (f : Mult t n) : Mult r n :=
  ⟨e.toLinearMap.comp f.val,fun a x ↦
    (h a (f.val x)).trans (congrArg e (f.prop a x))⟩

def Respects.push (h : Respects t r e) (n : ℕ) : Mult t n ≃ₗ[ℂ] Mult r n where
  toFun := post h
  invFun := post h.symm
  left_inv f := Subtype.ext (LinearMap.ext fun x ↦ e.symm_apply_apply (f.val x))
  right_inv f := Subtype.ext (LinearMap.ext fun x ↦ e.apply_symm_apply (f.val x))
  map_add' f g := Subtype.ext (LinearMap.ext fun x ↦ map_add e (f.val x) (g.val x))
  map_smul' c f := Subtype.ext (LinearMap.ext fun x ↦ map_smul e c (f.val x))

theorem respects_transport (hf : CartanIso C D e) : Respects t (t.transport hf) e := by
  intro a x
  simp only [Normal.hom_apply,Normal.action,Normal.transport,LinearMap.add_apply,
    LinearMap.smul_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
    map_smul,map_add]

end

/-- A simultaneous isometry of all three operators of a normal triple. -/
structure Model (t : Normal C) (l : ℕ) where
  A : StringFamily C l
  e : A.module ≃ₗ[ℂ] V
  iso : CartanIso (Blocks.total A).space C e
  intertwines : Respects (Blocks.triple A) t e

namespace Model
variable (P : Model t l)

def identify (i : Fin l) : (P.A.M i).V ≃ₗ[ℂ] Mult t i.val :=
  (atLength P.A i).trans (P.intertwines.push i.val)

theorem evaluate (i : Fin l) (x : (P.A.M i).V) (u : Std i.val) :
    (P.identify i x).val u = P.e (Pi.single i (pure i.val x u)) := rfl

end Model

open Analysis

theorem model_exists [FiniteDimensional ℂ V] {s : Kind} (hs : RowType C s 0)
    (h : t.E^l = 0) : Nonempty (Model t l) := by
  obtain ⟨A,he⟩ := (t.e.read_typed hs l).family hs
  let p := Blocks.triple A
  have hr : p.e.read _ = t.e.read l := (Blocks.read A).trans he
  have hn : p.E ^ (t.e.read l).length = 0 := A.nilpotent
  have hh := p.e.read_signature hn
  rw [hr,t.e.read_signature h] at hh
  obtain ⟨f,hf⟩ := (cartan_classification (C := (Blocks.total A).space) (D := C)
    rfl rfl).mpr hh.symm
  have hu := (Conjugate.of_preserves hf.toPreserves p.E).nilpotent hn
  have heq := Normal.equivalent_real.mpr
    ((real_orbit_iff (p.transport hf).e t.e hu h).mpr
      (congrArg SYD.point ((p.transport_E hf _).symm.trans hr)))
  obtain ⟨g,hg,hm⟩ := heq
  have hi : CartanIso (Blocks.total A).space C (f.trans g) :=
    ⟨⟨rfl,rfl,fun x y ↦ (hg.1.1 _ _).trans (hf.form x y),
        fun x ↦ (hg.1.2 _).trans (congrArg g (hf.real x))⟩,
      fun x ↦ (hg.2 _).trans (congrArg g (hf.cartan x))⟩
  have ht : Respects p t (f.trans g) :=
    fun a x ↦ (hm a (f x)).trans (congrArg g (respects_transport (t := p) hf a x))
  have hl : (t.e.read l).length = l := t.e.length_readFrom 0 l
  exact hl ▸ (show Nonempty (Model t (t.e.read l).length) from ⟨⟨A,f.trans g,hi,ht⟩⟩)

end St

end BMSZ.Cayley
