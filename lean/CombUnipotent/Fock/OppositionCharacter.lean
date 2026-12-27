import CombUnipotent.Fock.OppositionProjection
import CombUnipotent.Theory.GeneralLinearUnitaryCharacter

/-! # The two cancelling twists over the ordinary unitary group -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

variable {H : Type} [Group H] {g : GroupLabel} (e : H ≃* group g)

def project : H →* group (plain g) := (forget g).comp e.toMonoidHom

def theta : H ≃* H := (e.trans (involution g)).trans e.symm

theorem project_onto : Function.Surjective (project e) :=
  (forget_onto g).comp e.surjective

theorem project_theta (x : H) : project e (theta e x) = involution (plain g) (project e x) := by
  simp [project,theta,forget_involution]

/-- The Boolean records the dual side. Twist the original action by
the inverse square root and the dual action by the square root. -/
def character (dual : Bool) : H →* ℂ :=
  if dual then (scalar g).comp e.toMonoidHom
  else (scalar g).comp ((involution g).toMonoidHom.comp e.toMonoidHom)

theorem character_dual (x : H) : character e true x = scalar g (e x) := rfl

theorem character_original (x : H) : character e false x = (scalar g (e x))⁻¹ :=
  inverse_phase (e x)

theorem character_theta (x : H) : character e true (theta e x) = character e false x := by
  simp [character,theta]

theorem character_cancel (x : H) : character e false x * character e true x = 1 := by
  rw [character_original,character_dual,inv_mul_cancel₀ (scalar_ne_zero _)]

theorem character_ne_zero (dual : Bool) (x : H) : character e dual x ≠ 0 := by
  cases dual
  · rw [character_original]
    exact inv_ne_zero (scalar_ne_zero _)
  · exact scalar_ne_zero _

theorem character_unit (dual : Bool) (x : H) : Complex.normSq (character e dual x) = 1 := by
  have hs := scalar_unit (e x)
  rw [Complex.mul_conj,← Complex.ofReal_one,Complex.ofReal_inj] at hs
  cases dual
  · rw [character_original,Complex.normSq_inv,hs,inv_one]
  · exact hs

theorem character_kernel {x : H} (h : project e x = 1) (dual : Bool) :
    character e dual x * scalar g (e x) = 1 := by
  cases dual
  · exact character_cancel e x
  · rw [character_dual]
    rcases phase_kernel (x := e x) h with hs|hs <;> simp [hs]

def Genuine (P : Action H) : Prop :=
  ∀ x, project e x = 1 → ∀ v, P.act x v = scalar g (e x) • v

theorem genuine_iff (P : Action H) :
    Genuine e P ↔ ∀ x, project e x = 1 → scalar g (e x) = -1 → ∀ v, P.act x v = -v := by
  constructor
  · intro h x hx hs v
    rw [h x hx,hs,neg_one_smul]
  · intro h x hx v
    rcases phase_kernel (x := e x) hx with hs|hs
    · have he : x = 1 := e.injective (phase_injective
        (by rw [map_one,map_one]; exact hx) (by rw [map_one,map_one,hs]))
      rw [he,map_one,map_one,map_one,one_smul,one_apply_eq_self]
    · rw [hs,neg_one_smul,h x hx hs]

theorem genuine_plain (e : H ≃* group (plain g)) (P : Action H) : Genuine e P := by
  rw [genuine_iff]
  intro x _ he
  rw [plain_phase] at he
  norm_num at he

abbrev twisted (dual : Bool) (P : Action H) : Action H :=
  GLUnitary.twist (MonoidHom.id H) (character e dual) P

theorem twisted_kernel (dual : Bool) {P : Action H} (hp : Genuine e P) :
    (project e).ker ≤ (twisted e dual P).act.ker := by
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  apply LinearMap.ext
  intro v
  change P.V at v
  change character e dual x • P.act x v = v
  rw [hp _ hx,smul_smul,character_kernel e hx,one_smul]

end BMSZ.UnitaryFock.Opposition
