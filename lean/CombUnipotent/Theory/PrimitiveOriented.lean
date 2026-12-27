import CombUnipotent.Theory.PrimitiveMembership

/-! # Two fixed ideals on the same real group and the same smooth action -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual Topology

variable {T : Tower} {C : Charts T} {S : Stage} {a : T.A} {s : Kind} {z : Signs}
    {u : Position C S s z} {X : Smooth S}
open Annihilator

variable {C' : Charts T}
namespace Position

/-- A change of the ideal alone, keeping the realization, the invariant
algebra and the group fixed. -/
abbrev withIdeal (S : Stage) (J : TwoSidedIdeal S.R) : Stage :=
  {S with ideal := J}

/-- The two special charts use the same coordinates on the group.
The only extra adjoint information is invariance of the first ideal. -/
structure FixedPair (u : Position C S s z) (C' : Charts T) where
  I : TwoSidedIdeal S.R
  J : TwoSidedIdeal S.R
  first : S.ideal = I
  left : IsCoatom I
  right : IsCoatom J
  distinct : I ≠ J
  second : Position C' (withIdeal S J) s z
  agree : ∀ g : S.G, second.group g = u.group g
  stable : ∀ g : S.G, ∃ c : Adjoint S.dirs g, c.Carries I I

namespace FixedPair
variable (p : FixedPair u C')

def both : Set S.R := (p.I ⊓ p.J : TwoSidedIdeal S.R)

theorem actions (a : T.A) : p.second.action a = u.action a := by
  ext g x
  change (T.rep s z a).act (p.second.group g) x = (T.rep s z a).act (u.group g) x
  rw [p.agree]

def regular (q : u.Regular a) : p.second.Regular a where
  poly := q.poly
  count := q.count
  complete := q.complete
  strong := by rw [p.actions]; exact q.strong
  d := q.d
  derived := by rw [p.actions]; exact q.derived

theorem second_iff (q : u.Regular a) :
    C'.Belongs S.rows s z a ↔
      T.Irr s z a ∧ Genuine S.native.defining (u.action a) ∧ Annihilator.ideal q.d = p.J := by
  refine (p.regular q).belongs_iff.trans ?_
  rw [p.actions]
  change _ ∧ _ ∧ annihilator q.d = (p.J : Set S.R) ↔ _
  rw [← Annihilator.coe,SetLike.coe_set_eq]

theorem first_iff (q : u.Regular a) :
    C.Belongs S.rows s z a ↔
      T.Irr s z a ∧ Genuine S.native.defining (u.action a) ∧ Annihilator.ideal q.d = p.I := by
  rw [q.belongs_iff,p.first,← Annihilator.coe,SetLike.coe_set_eq]

include p in
theorem disjoint (hr : u.Differentiated) (a : T.A)
    (h₁ : C.Belongs S.rows s z a) (h₂ : C'.Belongs S.rows s z a) : False := by
  obtain ⟨X,hX,_⟩ := h₁.stage u
  obtain ⟨q⟩ := hr a (u.presents.mp hX).1
  exact p.distinct (((p.first_iff q).mp h₁).2.2.symm.trans ((p.second_iff q).mp h₂).2.2)

end FixedPair
end Position

end BMSZ.Theory
