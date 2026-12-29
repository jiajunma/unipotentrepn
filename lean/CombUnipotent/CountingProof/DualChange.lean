import CombUnipotent.CountingProof.DualSignQuotient
import CombUnipotent.Orbit.IndexTransport

/-! # Changes of coordinates in the group of the standard representation

A form-preserving linear equivalence induces a group equivalence
preserving scalar signs in both directions. It descends to the
quotient even when the scalar sign subgroup is trivial.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {D : Model n f V} {D' : Model n f W} {e : V ≃ₗ[ℂ] W}

def Coordinates (D : Model n f V) (D' : Model n f W) (e : V ≃ₗ[ℂ] W) : Prop :=
  ∀ x y, D'.B (e x) (e y) = D.B x y

theorem Coordinates.symm (h : Coordinates D D' e) : Coordinates D' D e.symm := by
  intro x y
  rw [← h, e.apply_symm_apply, e.apply_symm_apply]

theorem conjugate_mem (h : Coordinates D D' e) (g : V ≃ₗ[ℂ] V) (hg : g ∈ linearGroup D) :
    autEquiv e g ∈ linearGroup D' := by
  constructor
  · intro u v
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [aut_apply, aut_apply, h, h, hg.1]
  · intro ho
    exact (LinearEquiv.det_conj g e).trans (hg.2 ho)

def changeLinear (h : Coordinates D D' e) : linearGroup D ≃* linearGroup D' :=
  ((autEquiv e).subgroupMap (linearGroup D)).trans
    (MulEquiv.subgroupCongr (aut_map (conjugate_mem h) (conjugate_mem h.symm)))

theorem changeLinear_apply (h : Coordinates D D' e) (g : linearGroup D) (x : V) :
    (changeLinear h g).val (e x) = e (g.val x) := aut_apply e g.val x

theorem change_sign_iff (h : Coordinates D D' e) (g : linearGroup D) :
    changeLinear h g ∈ signs D' ↔ g ∈ signs D := by
  change (changeLinear h g = 1 ∨ (f = .cover ∧ ∀ x, (changeLinear h g).val x = -x)) ↔
    (g = 1 ∨ (f = .cover ∧ ∀ x, g.val x = -x))
  refine or_congr (changeLinear h).map_eq_one_iff (and_congr_right fun _ ↦ ?_)
  constructor
  · intro hg x
    apply e.injective
    rw [← changeLinear_apply h, hg, map_neg]
  · intro hg y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [changeLinear_apply h, hg, map_neg]

theorem change_signs (h : Coordinates D D' e) :
    (signs D).map (changeLinear h).toMonoidHom = signs D' := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact (change_sign_iff h g).mpr hg
  · intro k hk
    obtain ⟨g, rfl⟩ := (changeLinear h).surjective k
    exact ⟨g, (change_sign_iff h g).mp hk, rfl⟩

def changeGroup (h : Coordinates D D' e) : group D ≃* group D' :=
  QuotientGroup.congr (signs D) (signs D') (changeLinear h) (change_signs h)

theorem change_quotient (h : Coordinates D D' e) (g : linearGroup D) :
    changeGroup h (quotient D g) = quotient D' (changeLinear h g) := rfl

end BMSZ.Counting.DualGroup
