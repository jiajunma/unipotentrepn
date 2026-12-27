import CombUnipotent.Fock.CovariantPolar
import CombUnipotent.Fock.Projective

/-! # The unitary group and its determinant cover in any signature -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

namespace Signature
open Matrix
open scoped ComplexConjugate

abbrev Axis (g : GroupLabel) := Fin g.2.1 ⊕ Fin g.2.2

abbrev Sq (g : GroupLabel) := Matrix (Axis g) (Axis g) ℂ

abbrev V (g : GroupLabel) := Axis g → ℂ

def Q (g : GroupLabel) (v w : V g) : ℂ := ∑ i, sign i * v i * conj (w i)

def Unitary (g : GroupLabel) (A : Sq g) : Prop :=
  ∀ v w, Q g (A *ᵥ v) (A *ᵥ w) = Q g v w

def Phase (g : GroupLabel) (A : Sq g) (z : ℂ) : Prop :=
  if g.1 then z ^ 2 = A.det else z = 1

/-- Ordinary U(p,q) with phase fixed to 1, or its det-square-root
cover. This includes both zero-dimensional seeds. -/
def group (g : GroupLabel) : Subgroup ((Sq g)ˣ × ℂˣ) where
  carrier := {x | Unitary g x.1.val ∧ Phase g x.1.val x.2.val}
  one_mem' := by
    constructor
    · intro v w
      simp
    · simp [Phase]
  mul_mem' := by
    intro x y hx hy
    constructor
    · intro v w
      simp only [Prod.fst_mul,Units.val_mul,← mulVec_mulVec]
      rw [hx.1,hy.1]
    · have hx' := hx.2
      have hy' := hy.2
      cases h : g.1 <;> simp [Phase,h] at hx' hy' ⊢ <;>
        simp [hx',hy',mul_pow]
  inv_mem' := by
    intro x hx
    constructor
    · intro v w
      rw [← hx.1 ((x⁻¹).1.val *ᵥ v) ((x⁻¹).1.val *ᵥ w)]
      simp only [Prod.fst_inv,mulVec_mulVec,Units.mul_inv,one_mulVec]
    · have hx' := hx.2
      cases h : g.1 <;> simp only [Phase,h,Bool.false_eq_true,ite_false,ite_true] at hx' ⊢
      · apply mul_left_cancel₀ x.2.ne_zero
        rw [Prod.snd_inv,Units.mul_inv,mul_one,hx']
      · apply mul_left_cancel₀ (pow_ne_zero 2 x.2.ne_zero)
        trans (1 : ℂ)
        · rw [← mul_pow,Prod.snd_inv,Units.mul_inv,one_pow]
        · rw [hx',← Matrix.det_mul,Prod.fst_inv,Units.mul_inv,Matrix.det_one]

variable {g : GroupLabel}

def projection (g : GroupLabel) : group g →* Sq g :=
  (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (group g).subtype)

def scalar (g : GroupLabel) : group g →* ℂ :=
  (Units.coeHom _).comp ((MonoidHom.snd _ _).comp (group g).subtype)

theorem group_ext {x y : group g} (hm : projection g x = projection g y)
    (hz : scalar g x = scalar g y) : x = y := Subtype.ext (Prod.ext (Units.ext hm) (Units.ext hz))

theorem form_preserved (x : group g) : Unitary g (projection g x) := x.property.1

theorem phase_eq (x : group g) : Phase g (projection g x) (scalar g x) := x.property.2

theorem scalar_ne_zero (x : group g) : scalar g x ≠ 0 := x.val.2.ne_zero

theorem sign_real (i : Axis g) : conj (sign i) = sign i := by cases i <;> simp [sign]

theorem form_conjugate (v w : V g) : Q g (conj ∘ v) (conj ∘ w) = conj (Q g v w) := by
  simp only [Q,Function.comp_apply,map_sum,map_mul,sign_real]

theorem conjugate_preserves {A : Sq g} (hA : Unitary g A) : Unitary g (A.map (starRingEnd ℂ)) := by
  intro v w
  have eq (z : V g) : A.map (starRingEnd ℂ) *ᵥ z = conj ∘ (A *ᵥ (conj ∘ z)) := by
    funext i
    simp only [Function.comp_apply,RingHom.map_mulVec]
    have hz : (starRingEnd ℂ) ∘ conj ∘ z = z := by funext j; simp
    rw [hz]
  rw [eq,eq,form_conjugate,hA,form_conjugate,starRingEnd_self_apply]

end Signature

end BMSZ.UnitaryFock.Covariant
