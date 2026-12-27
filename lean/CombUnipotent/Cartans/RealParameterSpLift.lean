import CombUnipotent.Cartans.RealParameterSpConjugacy
import CombUnipotent.Cartans.RealFrameGeometry

/-! # Returning real Weyl element and imaginary signs of symplectic families -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}
open Cartans
variable [Fintype A] {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A} (h : Covariant d) (x : Param m e d)

abbrev Stab (x : Param m e d) :=
  MulAction.stabilizer (CartanSp.Cross B G) (point x)

theorem cross_chart (u : CartanSp.Cross B G) :
    (u • x).chart = x.chart * (block e u)⁻¹ := ((cross_iff _ _ _).mpr rfl).1

include h in
theorem exists_return (u : Stab x) : ∃ g, Conjugate g (u.val • x) x := by
  rw [← same h]
  exact (MulAction.mem_stabilizer_iff.mp u.property).symm

def returnMap (h : Covariant d) (x : Param m e d) (u : Stab x) : N t k A :=
  (exists_return h x u).choose

theorem returns (u : Stab x) : Conjugate (returnMap h x u) (u.val • x) x :=
  (exists_return h x u).choose_spec

theorem square (u : Stab x) :
    includeNormal (returnMap h x u) * x.chart = x.chart * block e u.val := by
  have he := (returns h x u).1
  rw [cross_chart,← mul_assoc] at he
  exact mul_inv_eq_iff_eq_mul.mp he.symm

/-- The homomorphism in (4.6) is recovered from conjugacy of Γ, prior
to comparison with the finite frame stabilizer. -/
def conjugator (h : Covariant d) (x : Param m e d) : Stab x →* N t k A where
  toFun := returnMap h x
  map_one' := by
    apply includeNormal_injective
    apply mul_right_cancel (b := x.chart)
    simpa using square h x 1
  map_mul' u w := by
    apply includeNormal_injective
    apply mul_right_cancel (b := x.chart)
    rw [square,map_mul,mul_assoc,square,← mul_assoc,square,mul_assoc,Subgroup.coe_mul,map_mul]

theorem conjugator_eq (u : Stab x) :
    includeNormal (conjugator h x u) = x.chart * block e u.val * x.chart⁻¹ :=
  eq_mul_inv_of_mul_eq (square h x u)

theorem stabilizer_iff (v : ParameterFrame m e) (hv : realize m e d v = x) (u : CartanSp.Cross B G) :
    u ∈ Stab x ↔ u ∈ v.Stab := by
  subst x
  change u • onPoints m e d v.point = onPoints m e d v.point ↔ u • v.point = v.point
  rw [← onPoints_action,(onPoints m e d).injective.eq_iff]

include h in
theorem compare_conjugator (v : ParameterFrame m e) (hv : realize m e d v = x) (u : Stab x) (w : v.Stab)
    (hu : u.val = w.val) : conjugator h x u = v.conjugate w := by
  apply includeNormal_injective
  rw [conjugator_eq,v.conjugate_eq,hu,← congrArg Param.chart hv,realize_chart]

variable [Fintype B] [Fintype G]

def actual (h : Covariant d) (x : Param m e d) : Line (CartanSp.Cross B G) :=
  onSubgroup (Stab x) ((imSign _ _ _).comp (conjugator h x))

def actual_change (h : Covariant d) (x : Param m e d)
    (v : ParameterFrame m e) (hv : realize m e d v = x) :
    InducingChange (MulEquiv.refl _) (actual h x) v.orbitLine where
  base := 1
  small := Equiv.subtypeEquiv (Equiv.refl _) (stabilizer_iff x v hv)
  square _ := by rw [one_mul,mul_one]; rfl
  sign u := congrArg (imSign _ _ _) (compare_conjugator h x v hv u _ rfl).symm

end BMSZ.Counting.CartanSp.Langlands
