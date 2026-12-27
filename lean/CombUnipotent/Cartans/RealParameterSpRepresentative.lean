import CombUnipotent.Cartans.RealParameterSpLift
import CombUnipotent.Cartans.RealParameterBRepresentative

/-! # Symplectic inducing lines at unrelated orbit representatives -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}
open Cartans
variable [Fintype A] {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A}

private theorem shift_square {H : Type} [Group H] (a b c u w : H) :
    a * b * a⁻¹ * (a * (c * u⁻¹)) = a * (c * u⁻¹) * (u*w*u⁻¹) ↔ b*c=c*w := by
  rw [mul_assoc (a*b),inv_mul_cancel_left,← mul_assoc (a*b),← mul_assoc a c,
    mul_assoc (a*c),mul_assoc u w,inv_mul_cancel_left,← mul_assoc (a*c),
    mul_left_inj,mul_assoc a b,mul_assoc a c,mul_right_inj]

omit [Fintype A] in
theorem move_returns (a b : N t k A) (v : ParameterFrame m e) (u w : CartanSp.Cross B G) :
    v.Returns w b ↔ (a • (u • v)).Returns (u*w*u⁻¹) (a*b*a⁻¹) := by
  apply and_congr
  · change b • v.data = v.data ↔ (a*b*a⁻¹) • (a • v.data) = a • v.data
    rw [mul_smul,inv_smul_smul,mul_smul,(MulAction.injective a).eq_iff]
  · change _ ↔ includeNormal _ * (includeNormal a * (v.chart * (block e u)⁻¹)) =
      includeNormal a * (v.chart * (block e u)⁻¹) * block e _
    rw [map_mul includeNormal,map_mul includeNormal,map_inv includeNormal,map_mul (block e),
      map_mul (block e),map_inv (block e),shift_square]

variable [Fintype B] [Fintype G]

omit [Fintype A] in
theorem shifted (a : N t k A) (v : ParameterFrame m e) (u : CartanSp.Cross B G) :
    Nonempty (InducingChange (MulEquiv.refl _) v.orbitLine (a • (u • v)).orbitLine) := by
  let z := a • (u • v)
  let χ := imSign (Fin t) A k
  refine compare_returns (χ := χ.comp v.conjugate) (ψ := χ.comp z.conjugate)
    v.returns_iff z.returns_iff (MulEquiv.refl _) u (MulAut.conj a)
    (MulAut.conj a).surjective (fun w b ↦ move_returns a b v u w) ?_
  intro x y hy
  have hg : z.Returns y.val (a * v.conjugate x * a⁻¹) := by
    rw [hy]
    exact (move_returns a _ v u _).mp (v.returns_conjugate x)
  change χ (z.conjugate y) = χ (v.conjugate x)
  rw [← z.unique _ _ hg,map_mul,map_mul,mul_comm (χ a),mul_assoc,← map_mul,
    mul_inv_cancel,map_one,mul_one]

theorem select (h : Covariant d) (x : Param m e d) (z : ParameterFrame m e)
    (u : CartanSp.Cross B G) (he : u • point x = onPoints m e d z.point) :
    Nonempty (InducingChange (MulEquiv.refl _) (actual h x) z.orbitLine) := by
  obtain ⟨v,hv⟩ := (realize m e d).surjective x
  have hc : z.point = u • v.point := by
    apply (onPoints m e d).injective
    rw [onPoints_action,← he,← hv]
    rfl
  obtain ⟨a,rfl⟩ := (ParameterFrame.point_eq z (u • v)).mp hc
  obtain ⟨k⟩ := shifted a v u
  exact ⟨CartanB.Langlands.changeBoth (actual_change h x v hv) k⟩

end BMSZ.Counting.CartanSp.Langlands
