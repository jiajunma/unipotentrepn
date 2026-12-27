import CombUnipotent.Cayley.GroupProduct
import CombUnipotent.Cayley.ComplexUnique
import CombUnipotent.Moment.Stabilizers

/-! # Projecting the nilpotent stabilizer onto its triple centralizer -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}

abbrev Central (t : Normal C) := graded.central C t.X

theorem lies (a : group t) : a.val ∈ Central t := by
  refine ⟨(member a).1,?_⟩
  simpa only [Normal.map_X] using! (member a).2 Sl.X

def sectionMap (t : Normal C) : group t →* Central t where
  toFun a := ⟨a.val,lies a⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem delta_central (a : Central t) : delta t.X t.X a.val.toLinearMap = 0 :=
  delta_zero.mpr a.prop.2

def Remainder (a : Central t) (b : group t) :=
  a.val.toLinearMap - b.val.toLinearMap ∈ range (delta t.X t.X)

theorem Remainder.self (a : group t) : Remainder (sectionMap t a) a := by
  change a.val.toLinearMap - a.val.toLinearMap ∈ _
  rw [sub_self]
  exact Submodule.zero_mem _

theorem Remainder.mul {a b : Central t} {u v : group t}
    (h : Remainder a u) (k : Remainder b v) : Remainder (a*b) (u*v) := by
  have he : delta t.X t.X v.val.toLinearMap = 0 := delta_central (sectionMap t v)
  have hm := (range (delta t.X t.X)).add_mem
    (compose_left (delta_central a) k) (compose_right h he)
  rw [mul_sub,sub_mul,sub_add_sub_cancel] at hm
  exact hm

variable [FiniteDimensional ℂ V]

theorem Remainder.unique {a : Central t} {u v : group t}
    (h : Remainder a u) (k : Remainder a v) : u = v := by
  have hu : Normal.Matches t t u.val.toLinearMap := (member u).2
  have hv : Normal.Matches t t v.val.toLinearMap := (member v).2
  have he : u.val.toLinearMap = v.val.toLinearMap := by
    apply (Normal.rotated_iff.mp hu).unique (Normal.rotated_iff.mp hv)
    rw [show t.rotated.E = t.X from t.map_X]
    simpa only [sub_sub_sub_cancel_left] using (range (delta t.X t.X)).sub_mem k h
  exact Subtype.ext (LinearEquiv.toLinearMap_injective he)

theorem projection_exists (a : Central t) : ∃ b : group t, Remainder a b := by
  obtain ⟨v,hv,hb,hl,hr⟩ := Normal.project_graded (s := t) (t := t)
    (u := a.val.toLinearMap) a.prop.2 a.prop.1.1 a.prop.1.2
  let b := LinearEquiv.ofBijective v (JM.isometric_bijective hb)
  have hk : b ∈ C.complexK := ⟨hb,(Reflection.l_fixed C v).mp hl⟩
  exact ⟨⟨b,hk,hv⟩,hr⟩

def projection (t : Normal C) : Central t →* group t where
  toFun a := (projection_exists a).choose
  map_one' := (projection_exists 1).choose_spec.unique (Remainder.self 1)
  map_mul' a b := (projection_exists _).choose_spec.unique
    ((projection_exists a).choose_spec.mul (projection_exists b).choose_spec)

theorem projects (a : Central t) : Remainder a (projection t a) :=
  (projection_exists a).choose_spec

theorem retract (a : group t) : projection t (sectionMap t a) = a :=
  (projects _).unique (Remainder.self a)

end Levi

end BMSZ.Cayley
