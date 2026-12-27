import CombUnipotent.Cartans.RealParameterDCoset

/-! # Real returning elements of type D including the proper subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanB (unitSign Directions lattice Split Frame)
variable {t s r n : ℕ} {A B G : Type} [Fintype A]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable (x : Parameter e o)

abbrev Stab (x : Parameter e o) :=
  MulAction.stabilizer (CartanSp.Cross B G) (point x)

theorem cross_chart (u : CartanSp.Cross B G) :
    (u • x).chart = x.chart * (block e u)⁻¹ := ((cross_iff _ _ _).mpr rfl).1

theorem exists_return (u : Stab x) : ∃ g, Conjugate g (u.val • x) x := by
  rw [← same]
  exact (MulAction.mem_stabilizer_iff.mp u.property).symm

def returnMap (x : Parameter e o) (u : Stab x) : N t s r A :=
  (exists_return x u).choose

theorem returns (u : Stab x) : Conjugate (returnMap x u) (u.val • x) x :=
  (exists_return x u).choose_spec

theorem square (u : Stab x) :
    incl (returnMap x u) * x.chart = x.chart * block e u.val := by
  have he := (returns x u).1
  rw [cross_chart,← mul_assoc] at he
  exact mul_inv_eq_iff_eq_mul.mp he.symm

/-- The homomorphism in (4.6) is recovered from conjugacy of Γ, prior
to comparison with the finite frame stabilizer. -/
def conjugator (x : Parameter e o) : Stab x →* N t s r A where
  toFun := returnMap x
  map_one' := by
    apply incl_injective
    apply mul_right_cancel (b := x.chart)
    simpa using square x 1
  map_mul' u w := by
    apply incl_injective
    apply mul_right_cancel (b := x.chart)
    rw [square,map_mul,mul_assoc,square,← mul_assoc,square,mul_assoc,Subgroup.coe_mul,map_mul]

theorem conjugator_eq (u : Stab x) :
    incl (conjugator x u) = x.chart * block e u.val * x.chart⁻¹ :=
  eq_mul_inv_of_mul_eq (square x u)

theorem stabilizer_iff (v : Packet s r e) (hv : realize e o v = x) (u : CartanSp.Cross B G) :
    u ∈ Stab x ↔ u ∈ v.Stab := by
  subst x
  change u • onPoints e o v.point = onPoints e o v.point ↔ u • v.point = v.point
  rw [← onPoints_action,(onPoints e o).injective.eq_iff]

theorem compare_conjugator (v : Packet s r e) (hv : realize e o v = x) (u : Stab x) (w : v.Stab)
    (hu : u.val = w.val) : conjugator x u = v.conjugate w := by
  apply incl_injective
  rw [conjugator_eq,v.conjugate_eq,hu,← congrArg Parameter.chart hv,realize_chart]

variable [Fintype B] [Fintype G]

theorem proper_return (u : Stab x) :
    conjugator x u ∈ proper _ _ _ _ ↔ u.val ∈ Wreath.joint B G := by
  change parity (incl (conjugator x u)) = 1 ↔ parity (Roots.blocks u.val) = 1
  rw [conjugator_eq,map_mul,map_mul,Wreath.parity_inv,mul_comm (parity x.chart),
    mul_assoc,parity_sq,mul_one]
  exact iff_of_eq (congrArg (· = (1:ℂ)) (parity_rename e (Roots.blocks u.val)))

theorem orientation_action (u : CartanSp.Cross B G) :
    parity (u • x).chart = parity x.chart ↔ u ∈ Wreath.joint B G := by
  obtain ⟨v,rfl⟩ := (realize e o).surjective x
  rw [realize_cross]
  exact proper_action v u

omit [Fintype B] [Fintype G] in
theorem proper_conjugacy (y : Parameter e o) :
    point x = point y ∧ parity x.chart = parity y.chart ↔
      ∃ g : proper (Fin t) A s r, Conjugate g.val y x := by
  obtain ⟨v,rfl⟩ := (realize e o).surjective x
  obtain ⟨z,rfl⟩ := (realize e o).surjective y
  change onPoints e o v.point = onPoints e o z.point ∧ orientation v.raw = orientation z.raw ↔ _
  rw [(onPoints e o).injective.eq_iff,proper_point]
  apply exists_congr
  intro g
  rw [conjugate_iff,realize_real,(realize e o).injective.eq_iff,eq_comm]

theorem fixed_proper (u : Wreath.joint B G) :
    u.val • point x = point x ↔
      ∃ g : proper (Fin t) A s r, Conjugate g.val (u.val • x) x := by
  rw [← proper_conjugacy,iff_true_intro ((orientation_action x _).mpr u.property).symm,
    and_true,eq_comm]
  rfl

end BMSZ.Counting.CartanD.Langlands
