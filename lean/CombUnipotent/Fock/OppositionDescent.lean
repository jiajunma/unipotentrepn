import CombUnipotent.Fock.OppositionCharacter

/-! # Descent of the twisted smooth-vector action to ordinary U(p,q) -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

open InducedUnitary UnitaryLift

variable {H : Type} [Group H] {g : GroupLabel} {e : H ≃* group g}
  {P : Action H}

def quotient (e : H ≃* group g) : H ⧸ (project e).ker ≃* group (plain g) :=
  QuotientGroup.quotientKerEquivOfSurjective (project e) (project_onto e)

theorem quotient_apply (x : H) : quotient e x = project e x := rfl

theorem quotient_symm (x : H) : (quotient e).symm (project e x) = x := by
  rw [← quotient_apply,MulEquiv.symm_apply_apply]

/-- The actual descended representation, viewed on the original
topological vector space. -/
abbrev down (dual : Bool) (hp : Genuine e P) : Action (group (plain g)) where
  V := P.V
  act := by
    let Y := descend (twisted e dual P) _ (twisted_kernel e dual hp)
    exact Y.act.comp (quotient e).symm.toMonoidHom
  cont x := (descend (twisted e dual P) _ (twisted_kernel e dual hp)).cont ((quotient e).symm x)

theorem down_apply (dual : Bool) (hp : Genuine e P) (x : H) (v : P.V) :
    (down dual hp).act (project e x) v = character e dual x • P.act x v := by
  change (descend (twisted e dual P) _ (twisted_kernel e dual hp)).act
    ((quotient e).symm (project e x)) v = _
  rw [quotient_symm]
  rfl

theorem down_stable (dual : Bool) (hp : Genuine e P) (W : Submodule ℂ P.V) :
    (∀ x v, v ∈ W → (down dual hp).act x v ∈ W) ↔ ∀ y v, v ∈ W → P.act y v ∈ W := by
  constructor
  · intro h x v hv
    have hx := h (project e x) v hv
    rw [down_apply] at hx
    exact (W.smul_mem_iff (character_ne_zero e dual x)).mp hx
  · intro h x v hv
    obtain ⟨y,rfl⟩ := project_onto e x
    rw [down_apply]
    exact W.smul_mem _ (h y v hv)

theorem down_simple (dual : Bool) (hp : Genuine e P) : (down dual hp).Simple ↔ P.Simple := by
  constructor
  · intro h
    exact ⟨h.1,fun W hc hw ↦ h.2 W hc ((down_stable dual hp W).mpr hw)⟩
  · intro h
    exact ⟨h.1,fun W hc hw ↦ h.2 W hc ((down_stable dual hp W).mp hw)⟩

theorem down_form (dual : Bool) (hp : Genuine e P) (Q : BMSZ.Orbit.Hermitian P.V)
    (x : H) (v w : P.V) :
    Q.B ((down dual hp).act (project e x) v) ((down dual hp).act (project e x) w) =
      Q.B (P.act x v) (P.act x w) := by
  rw [down_apply,down_apply,Q.smul,Q.smul_right,← mul_assoc,Complex.mul_conj,
    character_unit,Complex.ofReal_one,one_mul]

theorem down_unitary (dual : Bool) (hp : Genuine e P) :
    Unitarizable (down dual hp) ↔ Unitarizable P := by
  constructor
  · rintro ⟨Q,hc,hd,hi⟩
    exact ⟨Q,hc,hd,fun x v w ↦ (down_form dual hp Q x v w).symm.trans (hi _ v w)⟩
  · rintro ⟨Q,hc,hd,hi⟩
    refine ⟨Q,hc,hd,?_⟩
    intro y v w
    obtain ⟨x,rfl⟩ := project_onto e y
    exact (down_form dual hp Q x v w).trans (hi _ v w)

end BMSZ.UnitaryFock.Opposition
