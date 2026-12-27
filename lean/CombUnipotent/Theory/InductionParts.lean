import CombUnipotent.Theory.InductionKernel

/-! # The three mixed packet tests pass through an arbitrary smooth composition series -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
  {a b c : T.A} {u : Position C S s z}

namespace Position
variable (u) (e : UnitaryLift.ShortExact (T.rep s z a) (T.rep s z b) (T.rep s z c))
  (i : u.Regular a) (j : u.Regular b) (k : u.Regular c)

include e in
theorem central_sub (h : Infinitesimal j.d S.center.incl (S.center.character S.rows)) :
    Infinitesimal i.d S.center.incl (S.center.character S.rows) := by
  have := j.poly
  have := Analysis.SectionTen.Moment.separating (X := (T.rep s z b).V)
  intro t x
  apply e.closed.injective
  rw [i.derived.intertwine j.derived e.i (u.subMap e),h,map_smul]

include e in
theorem central_quotient (h : Infinitesimal j.d S.center.incl (S.center.character S.rows)) :
    Infinitesimal k.d S.center.incl (S.center.character S.rows) := by
  have := k.poly
  have := Analysis.SectionTen.Moment.separating (X := (T.rep s z c).V)
  intro t x
  obtain ⟨x,rfl⟩ := e.onto x
  rw [← j.derived.intertwine k.derived e.q (u.quotMap e),h,map_smul]

include e in
theorem genuine_sub (h : Genuine S.native.defining (u.action b)) :
    Genuine S.native.defining (u.action a) := by
  intro hs g hg hn x
  apply e.closed.injective
  rw [u.subMap e,h hs g hg hn,map_neg]

include e in
theorem genuine_quotient (h : Genuine S.native.defining (u.action b)) :
    Genuine S.native.defining (u.action c) := by
  intro hs g hg hn x
  obtain ⟨x,rfl⟩ := e.onto x
  rw [← u.quotMap e,h hs g hg hn,map_neg]

include e in
theorem parts (h : u.BoundedClass j) :
    u.BoundedClass i ∧ u.BoundedClass k := by
  obtain ⟨_,hv⟩ := h.bounded
  obtain ⟨_,_,ha,hc,_⟩ := u.cycle_add e hv
  exact ⟨⟨u.genuine_sub e h.genuine,u.central_sub e i j h.central,⟨_,ha⟩⟩,
    ⟨u.genuine_quotient e h.genuine,u.central_quotient e j k h.central,⟨_,hc⟩⟩⟩

include i in
theorem ac_read (ha : a ∈ T.cw s z) {v : MarkedCycle} (hv : S.cycles.has (u.action a) v) :
    C.ac S.rows s z a = v := by
  have h := ((i.presents ha).has hv).read
  rwa [u.kind,u.sign] at h

include e i k in
theorem class_add (ha : a ∈ T.cw s z) (hb : b ∈ T.cw s z)
    (hc : c ∈ T.cw s z) (h : u.BoundedClass j) :
    C.ac S.rows s z b = C.ac S.rows s z a + C.ac S.rows s z c := by
  obtain ⟨_,hv⟩ := h.bounded
  obtain ⟨_,_,hu,hw,he⟩ := u.cycle_add e hv
  rw [u.ac_read i ha hu,u.ac_read j hb hv,u.ac_read k hc hw,he]

end Position

end BMSZ.Theory
