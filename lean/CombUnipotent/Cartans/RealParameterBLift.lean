import CombUnipotent.Cartans.RealParameterBConjugacy
import CombUnipotent.Cartans.FamilyBLines

/-! # The real returning element and its imaginary sign on each family -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans
variable {t s r : ℕ} {A B G : Type} [Fintype A] {e : B ⊕ G ≃ Axis t s r A}
  {d : ChoiceOfRoots t s r A} (h : Covariant d) (x : Parameter e d)

abbrev Stab (x : Parameter e d) :=
  MulAction.stabilizer (IntegralWeyl B G) (point x)

theorem cross_chart (u : IntegralWeyl B G) :
    (u • x).chart = x.chart * (block e u)⁻¹ := ((cross_iff _ _ _).mpr rfl).1

include h in
theorem exists_return (u : Stab x) : ∃ g, Conjugate g (u.val • x) x := by
  rw [← same h]
  exact (MulAction.mem_stabilizer_iff.mp u.property).symm

def returnMap (h : Covariant d) (x : Parameter e d) (u : Stab x) : N t s r A :=
  (exists_return h x u).choose

theorem returns (u : Stab x) : Conjugate (returnMap h x u) (u.val • x) x :=
  (exists_return h x u).choose_spec

theorem square (u : Stab x) :
    realIncl (returnMap h x u) * x.chart = x.chart * block e u.val := by
  have he := (returns h x u).1
  rw [cross_chart,← mul_assoc] at he
  exact mul_inv_eq_iff_eq_mul.mp he.symm

/-- The homomorphism in (4.6) is recovered from conjugacy of Γ, prior
to comparison with the finite frame stabilizer. -/
def conjugator (h : Covariant d) (x : Parameter e d) : Stab x →* N t s r A where
  toFun := returnMap h x
  map_one' := by
    apply realIncl_injective
    apply mul_right_cancel (b := x.chart)
    simpa using square h x 1
  map_mul' u w := by
    apply realIncl_injective
    apply mul_right_cancel (b := x.chart)
    rw [square,map_mul,mul_assoc,square,← mul_assoc,square,mul_assoc,Subgroup.coe_mul,map_mul]

theorem conjugator_eq (u : Stab x) :
    realIncl (conjugator h x u) = x.chart * block e u.val * x.chart⁻¹ :=
  eq_mul_inv_of_mul_eq (square h x u)

theorem stabilizer_iff (v : Frame e) (hv : realize e d v = x) (u : IntegralWeyl B G) :
    u ∈ Stab x ↔ u ∈ v.Stab := by
  subst x
  change u • onPoints e d v.point = onPoints e d v.point ↔ u • v.point = v.point
  rw [← onPoints_action,(onPoints e d).injective.eq_iff]

include h in
theorem compare_conjugator (v : Frame e) (hv : realize e d v = x) (u : Stab x) (w : v.Stab)
    (hu : u.val = w.val) : conjugator h x u = v.conjugate w := by
  apply realIncl_injective
  rw [conjugator_eq,v.conjugate_eq,hu,← congrArg Parameter.chart hv,realize_chart]

variable [Fintype B] [Fintype G]

def actual (h : Covariant d) (x : Parameter e d) : Line (IntegralWeyl B G) :=
  onSubgroup (Stab x) ((imaginaryChar _ _ _ _).comp (conjugator h x))

def actual_change (h : Covariant d) (x : Parameter e d)
    (v : Frame e) (hv : realize e d v = x) :
    InducingChange (MulEquiv.refl _) (actual h x) v.orbitLine where
  base := 1
  small := Equiv.subtypeEquiv (Equiv.refl _) (stabilizer_iff x v hv)
  square _ := by rw [one_mul,mul_one]; rfl
  sign u := congrArg (imaginaryChar _ _ _ _) (compare_conjugator h x v hv u _ rfl).symm

end BMSZ.Counting.CartanB.Langlands
