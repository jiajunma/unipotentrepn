import CombUnipotent.Fock.OppositionDescent
import CombUnipotent.Fock.CovariantTransfer

/-! # The comparison with the smooth contragredient after descent -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

open UnitaryLift

variable {H : Type} [Group H] {g : GroupLabel} {e : H ≃* group g}
  {P D : Action H}

theorem Genuine.dual (hp : Genuine e P) (C : Conjugates P D) : Genuine e D := by
  rw [genuine_iff] at hp ⊢
  intro x hx hs v
  obtain ⟨u,rfl⟩ := C.e.surjective v
  rw [← C.equiv,hp x hx hs,map_neg]

theorem character_conj (e : H ≃* group g) (x : H) :
    conj (character e false x) = character e true x :=
  starRingEnd_self_apply (scalar g (e x))

variable (hp : Genuine e P) (hd : Genuine e D)

/-- The original evaluation pairing descends without renormalization. -/
def evaluation (E : DualPair P D) : DualPair (down false hp) (down true hd) where
  eval := E.eval
  cont := E.cont
  detects := E.detects
  invariant := by
    intro y v w
    obtain ⟨x,rfl⟩ := project_onto e y
    rw [down_apply,down_apply,map_smul E.eval,LinearMap.smul_apply,map_smul,smul_smul,
      character_cancel,one_smul,E.invariant]

/-- The antilinear equivalence for the smooth dual of a unitary
representation also descends. -/
def conjugates (C : Conjugates P D) : Conjugates (down false hp) (down true hd) where
  e := C.e
  cont := C.cont
  inverse := C.inverse
  equiv := by
    intro y v
    obtain ⟨x,rfl⟩ := project_onto e y
    rw [down_apply,down_apply,map_smulₛₗ,character_conj,C.equiv]

def pullComparison
    (C : Comparison (involution (plain g)) (down false hp) (down true hd)) :
    Comparison (theta e) P D where
  E := C.E
  intertwines := by
    intro x v
    have h := C.intertwines (project e x) v
    rw [← project_theta,down_apply,down_apply,map_smul,character_theta] at h
    exact smul_right_injective _ (character_ne_zero e false x) h

def pushComparison (C : Comparison (theta e) P D) :
    Comparison (involution (plain g)) (down false hp) (down true hd) where
  E := C.E
  intertwines := by
    intro y v
    obtain ⟨x,rfl⟩ := project_onto e y
    rw [← project_theta,down_apply,down_apply,map_smul,character_theta,C.intertwines]

theorem comparison_iff :
    Nonempty (Comparison (involution (plain g)) (down false hp) (down true hd)) ↔
      Nonempty (Comparison (theta e) P D) :=
  ⟨fun h ↦ h.map (pullComparison hp hd),fun h ↦ h.map (pushComparison hp hd)⟩

end BMSZ.UnitaryFock.Opposition
