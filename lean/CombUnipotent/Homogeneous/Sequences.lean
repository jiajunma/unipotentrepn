import CombUnipotent.Homogeneous.Transport

/-! # Short exact sequences on all lifts and on the isotropy representation -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

namespace Datum
variable {A B C : Datum U r}

/-- Exactness of the vector space sequence at a lift of an orbit point. -/
def ShortAt (f : Hom A B) (q : Hom B C) (z : G) : Prop :=
  Function.Injective (f.app z) ∧ range (f.app z) = ker (q.app z) ∧ Function.Surjective (q.app z)

theorem ShortAt.transport {f : Hom A B} {q : Hom B C} {a : G} (h : ShortAt f q a) (b : G) :
    ShortAt f q b := by
  obtain ⟨hi,he,hs⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro x y h
    apply (A.transport b a).injective
    apply hi
    change f.app a (A.move b a x) = f.app a (A.move b a y)
    rw [f.moves,f.moves,h]
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      apply mem_ker.mpr
      apply (C.transport b a).injective
      rw [map_zero]
      change C.move b a _ = _
      rw [← q.moves,← f.moves]
      exact mem_ker.mp (he ▸ mem_range_self (f.app a) _)
    · intro hx
      have hy : B.move b a x ∈ ker (q.app a) := by
        rw [mem_ker,q.moves,mem_ker.mp hx,map_zero]
      rw [← he] at hy
      obtain ⟨y,hy⟩ := hy
      exact ⟨A.move a b y,by rw [f.moves,hy,B.move_comp,B.move_self]⟩
  · intro x
    obtain ⟨y,hy⟩ := hs (C.move b a x)
    exact ⟨B.move a b y,by rw [q.moves,hy,C.move_comp,C.move_self]⟩

def Exact (A B C : Datum U r) : Prop := ∃ (f : Hom A B) (q : Hom B C), ∀ g, ShortAt f q g

theorem exact_iff : Exact A B C ↔ Stabilizer.Exact A.fibre B.fibre C.fibre := by
  constructor
  · rintro ⟨f,q,h⟩
    obtain ⟨hi,he,hs⟩ := h 1
    exact ⟨f.same,q.same.symm,⟨f.app 1,q.app 1,hi,hs,he,
      fun g x ↦ f.atOne.comm g.val _ g.prop x,fun g y ↦ q.atOne.comm g.val g.prop _ y⟩⟩
  · rintro ⟨ha,hc,⟨d⟩⟩
    let j : Intertwiner A B := ⟨ha,d.j,fun u _ hb x ↦ d.left ⟨u,hb⟩ x⟩
    let p : Intertwiner B C := ⟨hc.symm,d.q,fun u hb _ y ↦ d.right ⟨u,hb⟩ y⟩
    have h : ShortAt j.extend p.extend 1 := by
      have hj : j.extend.app 1 = j.map := congrArg Intertwiner.map j.atOne_extend
      have hp : p.extend.app 1 = p.map := congrArg Intertwiner.map p.atOne_extend
      rw [ShortAt,hj,hp]
      exact ⟨d.inj,d.exact,d.onto⟩
    exact ⟨_,_,h.transport⟩

end Datum

/-- The presentation on all polynomial gluing and transport data. -/
def descent (U : α → Subgroup G) (r : G → ι → ℂ) : Fibres α where
  ι := Datum U r
  base := Datum.base
  fibre := Datum.space
  sequence := Datum.Exact
  same := by rintro A B C ⟨j,q,_⟩; exact ⟨j.same,q.same⟩
  exact := by
    rintro A B C ⟨j,q,he⟩
    obtain ⟨hi,hk,hs⟩ := he 1
    exact ⟨_,_,hi,LinearMap.exact_iff.mpr hk.symm,hs⟩

end BMSZ.Homogeneous
