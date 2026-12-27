import CombUnipotent.Cartans.RealParameterBLift

/-! # Independence of the chosen real parameter and Weyl orbit representative -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans
variable {t s r : ℕ} {A B G : Type} [Fintype A] {e : B ⊕ G ≃ Axis t s r A}
  {d : ChoiceOfRoots t s r A}

private theorem shift_square {H : Type} [Group H] (a b c u w : H) :
    a * b * a⁻¹ * (a * (c * u⁻¹)) = a * (c * u⁻¹) * (u*w*u⁻¹) ↔ b*c=c*w := by
  rw [mul_assoc (a*b),inv_mul_cancel_left,← mul_assoc (a*b),← mul_assoc a c,
    mul_assoc (a*c),mul_assoc u w,inv_mul_cancel_left,← mul_assoc (a*c),
    mul_left_inj,mul_assoc a b,mul_assoc a c,mul_right_inj]

omit [Fintype A] in
theorem move_returns (a b : N t s r A) (v : Frame e) (u w : IntegralWeyl B G) :
    v.Returns w b ↔ (a • (u • v)).Returns (u*w*u⁻¹) (a*b*a⁻¹) := by
  apply and_congr
  · change b • v.data = v.data ↔ (a*b*a⁻¹) • (a • v.data) = a • v.data
    rw [mul_smul,inv_smul_smul,mul_smul,(MulAction.injective a).eq_iff]
  · change _ ↔ realIncl _ * (realIncl a * (v.chart * (block e u)⁻¹)) =
      realIncl a * (v.chart * (block e u)⁻¹) * block e _
    rw [map_mul realIncl,map_mul realIncl,map_inv realIncl,map_mul (block e),
      map_mul (block e),map_inv (block e),shift_square]

def shifted (a : N t s r A) (v : Frame e) (u : IntegralWeyl B G) :
    Frame.Comparison v (a • (u • v)) (MulEquiv.refl _) where
  normal b := a*b*a⁻¹
  onto := (MulAut.conj a).surjective
  shift := u
  square w b := move_returns a b v u w
  sign b := by
    let χ := imaginaryChar (Fin t) A s r
    change χ (a*b*a⁻¹) = χ b
    rw [map_mul,map_mul,mul_comm (χ a),mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

def changeBoth {K : Type} [Group K] {L M N : Line K}
    (E : InducingChange (MulEquiv.refl _) L M) (F : InducingChange (MulEquiv.refl _) M N) :
    InducingChange (MulEquiv.refl _) L N where
  base := E.base * F.base
  small := E.small.trans F.small
  square x := by
    rw [trans_apply,mul_assoc,F.square,← mul_assoc,MulEquiv.refl_apply,E.square,mul_assoc]
  sign x := (F.sign _).trans (E.sign x)

variable [Fintype B] [Fintype G]

theorem select (h : Covariant d) (x : Parameter e d) (z : Frame e)
    (u : IntegralWeyl B G) (he : u • point x = onPoints e d z.point) :
    Nonempty (InducingChange (MulEquiv.refl _) (actual h x) z.orbitLine) := by
  obtain ⟨v,hv⟩ := (realize e d).surjective x
  have hc : z.point = u • v.point := by
    apply (onPoints e d).injective
    rw [onPoints_action,← he,← hv]
    rfl
  obtain ⟨a,rfl⟩ := (Frame.point_eq z (u • v)).mp hc
  exact ⟨changeBoth (actual_change h x v hv) (shifted a v u).change⟩

end BMSZ.Counting.CartanB.Langlands
