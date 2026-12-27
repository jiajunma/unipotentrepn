import CombUnipotent.Cartans.RealParameterDLift

/-! # The genuine subgroup stabilizer and its lift to the real normalizer -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans Orbit Symbols Continuation
open CartanB.Langlands (Axis N)
variable {t s r n : ℕ} {A B G : Type} [Fintype A] [Fintype B] [Fintype G]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}
  (x : Parameter e o)

abbrev Physical (x : Parameter e o) :=
  MulAction.stabilizer (Wreath.joint B G) (point x)

def enlarge (x : Parameter e o) : Physical x →* Stab x :=
  ((Wreath.joint B G).subtype.comp (Physical x).subtype).codRestrict (Stab x)
    (fun u ↦ u.property)

def physicalLift (x : Parameter e o) : Physical x →* proper (Fin t) A s r :=
  ((conjugator x).comp (enlarge x)).codRestrict (proper _ _ _ _)
    (fun u ↦ (proper_return x _).mpr u.val.property)

theorem lift_returns (u : Physical x) :
    Conjugate (physicalLift x u).val (u.val.val • x) x :=
  returns x (enlarge x u)

def imaginary (x : Parameter e o) : Physical x →* ℂ :=
  (sign (Fin t) A s r false).comp ((proper _ _ _ _).subtype.comp (physicalLift x))

theorem imaginary_formula (u : Physical x) :
    imaginary x u = signD (physicalLift x u).val := sign_D _

theorem imaginary_sq (u : Physical x) : imaginary x u * imaginary x u = 1 :=
  sign_sq false (physicalLift x u).val

variable (v : Packet s r e) (a : CartanSp.Cross B G) (u : Wreath.joint B G)
  (h : u.val • point x = onPoints e o (a • v.point))

include h in
theorem comparison_chart : ∃ g : N t s r A,
    incl g * x.chart = v.chart * block e (a⁻¹ * u.val) := by
  have hh : point (a • realize e o v) = point (u.val • x) := by
    rw [onPoints_action] at h
    exact h.symm
  obtain ⟨g,hg,_⟩ := (same _ _).mp hh
  rw [cross_chart,cross_chart,realize_chart,← mul_assoc] at hg
  refine ⟨g,?_⟩
  rw [map_mul,map_inv,← mul_assoc]
  exact mul_inv_eq_iff_eq_mul.mp hg.symm

include h in
theorem compare_lift (k : Physical x) (l : v.Stab)
    (hl : a * l.val = u.val * k.val.val * u.val⁻¹ * a) :
    sign _ _ _ _ false (v.conjugate l) = imaginary x k := by
  obtain ⟨g,hg⟩ := comparison_chart x v a u h
  let b := (physicalLift x k).val
  have hb : incl b * x.chart = x.chart * block e k.val.val := square x (enlarge x k)
  have he : l.val * (a⁻¹*u.val) = a⁻¹*u.val*k.val.val := by
    apply mul_left_cancel (a := a)
    rw [← mul_assoc,hl]
    group
  have hv : v.conjugate l * g = g * b := by
    apply incl_injective
    apply mul_right_cancel (b := x.chart)
    rw [map_mul,map_mul,mul_assoc,mul_assoc,hg,hb,← mul_assoc,← mul_assoc,hg,
      (v.returns_conjugate l).2,mul_assoc,← map_mul,he,map_mul,mul_assoc]
  have hs := congrArg (sign (Fin t) A s r false) hv
  rw [map_mul,map_mul,mul_comm _ (sign _ _ _ _ _ g)] at hs
  exact mul_left_cancel₀ (IsUnit.ne_zero ((Group.isUnit g).map _)) hs

end BMSZ.Counting.CartanD.Langlands
