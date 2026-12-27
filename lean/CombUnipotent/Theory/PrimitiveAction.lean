import CombUnipotent.Theory.PrimitiveStage

/-! # Read the differentiated annihilator and the central sign on the fixed representative -/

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

namespace Position
namespace Regular

variable (q : u.Regular a)

theorem identified (ha : C.Belongs S.rows s z a) :
    T.Irr s z a ∧ Genuine S.native.defining (u.action a) ∧ annihilator q.d = S.ideal := by
  obtain ⟨Y,hY,h⟩ := ha.stage u
  have hi : T.Irr S.sig.kind S.signs a := hY.irr h
  rw [u.kind,u.sign] at hi
  obtain ⟨_,i,he⟩ := u.presents.mp hY
  have hp := q.poly
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  have hh := Y.compat.intertwine q.derived i.toContinuousLinearMap he
  refine ⟨hi,?_,?_⟩
  · intro hm g hg hn x
    obtain ⟨y,rfl⟩ := i.surjective x
    change (T.rep s z a).act (u.group g) (i y) = -i y
    rw [← he,h.genuine hm g hg hn,map_neg]
  · rw [← h.ideal]
    ext r
    change (∀ x, q.d r x = 0) ↔ ∀ y, Y.d r y = 0
    constructor
    · intro k y
      apply i.injective
      exact (hh r y).trans ((k _).trans (map_zero _).symm)
    · intro k x
      obtain ⟨y,rfl⟩ := i.surjective x
      exact (hh r y).symm.trans ((congrArg i (k y)).trans (map_zero _))

theorem belongs_iff :
    C.Belongs S.rows s z a ↔
      T.Irr s z a ∧ Genuine S.native.defining (u.action a) ∧ annihilator q.d = S.ideal := by
  refine ⟨q.identified,?_⟩
  rintro ⟨hi,hg,hk⟩
  exact ⟨S,q.smooth,rfl,u.kind,u.sign,q.presents hi.1,hi.2.1,simple (u := u) hi,hg,hk⟩

end Regular
end Position

end BMSZ.Theory
