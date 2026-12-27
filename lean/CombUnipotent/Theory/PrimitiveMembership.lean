import CombUnipotent.Theory.PrimitiveAction

/-! # Recover the paper definition (2.2) for the single and exchanged cases -/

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

/-- The two cases with a single annihilator for the full group.
In the second, the two maximal ideals are interchanged by an
actual group element as in (12.2). -/
inductive SingleIdeal (S : Stage) : Prop where
  | maximal (I : TwoSidedIdeal S.R) (hi : IsCoatom I) (e : S.ideal = I)
  | pair (I J : TwoSidedIdeal S.R) (hi : IsCoatom I) (hj : IsCoatom J) (hne : I ≠ J)
      (e : S.ideal = (I ⊓ J : TwoSidedIdeal S.R)) (g : S.G) (c : Adjoint S.dirs g)
      (exchange : c.Carries I J) (back : c.Carries J I)

namespace Position

/-- In JAMS (2.2) the ideal is only required to act by zero.
The CW class and its differentiated representation are the ones used
for all comparisons of the two-sided ideals. -/
def Killed (u : Position C S s z) (K : Set S.R) (a : T.A) :=
  T.Irr s z a ∧ Genuine S.native.defining (u.action a) ∧
    ∃ q : u.Regular a, K ⊆ annihilator q.d

def Differentiated (u : Position C S s z) : Prop := ∀ a, a ∈ T.cw s z → Nonempty (u.Regular a)

namespace Regular

theorem agree (q p : u.Regular a) : q.d = p.d := by
  have := q.poly
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  exact q.derived.unique p.derived

theorem killed_iff (q : u.Regular a) (K : Set S.R) :
    u.Killed K a ↔
      T.Irr s z a ∧ Genuine S.native.defining (u.action a) ∧ K ⊆ annihilator q.d := by
  refine ⟨?_,fun ⟨hi,hg,hk⟩ ↦ ⟨hi,hg,q,hk⟩⟩
  rintro ⟨hi,hg,p,hk⟩
  exact ⟨hi,hg,by rwa [q.agree p]⟩

theorem single (q : u.Regular a) (hi : T.Irr s z a) (hp : SingleIdeal S) :
    S.ideal ⊆ annihilator q.d ↔ annihilator q.d = S.ideal := by
  have := q.poly
  have := hi.2.1
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  rw [← Annihilator.coe]
  cases hp with
  | maximal I hm e =>
    rw [e,SetLike.coe_set_eq]
    exact maximal hm
  | pair I J hI hJ hn e g c h₁ h₂ =>
    rw [e,SetLike.coe_set_eq]
    exact exchanged hI hJ hn (c.moves q.derived h₁) (c.moves q.derived h₂)

end Regular

theorem killed_belongs (hr : u.Differentiated) (hp : SingleIdeal S) (a : T.A) :
    u.Killed S.ideal a ↔ C.Belongs S.rows s z a := by
  by_cases ha : a ∈ T.cw s z
  · obtain ⟨q⟩ := hr _ ha
    rw [q.belongs_iff,q.killed_iff]
    exact and_congr_right fun hi ↦ and_congr Iff.rfl (q.single hi hp)
  · refine iff_of_false (fun h ↦ ha h.1.1) ?_
    intro h
    obtain ⟨Y,hY,_⟩ := h.stage u
    exact ha (u.presents.mp hY).1

end Position

end BMSZ.Theory
