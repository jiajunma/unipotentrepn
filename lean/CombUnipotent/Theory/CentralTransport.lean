import CombUnipotent.Theory.CentralChart
import CombUnipotent.Theory.TypeAPacketAtlas

/-! # The vanishing condition for any realization in the smooth category -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket InducedUnitary

namespace Position
variable {T : Tower} {S : Stage} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {X : Action (T.G s z)} {a : T.A} {K : Set S.R}

/-- Use the group coordinates of the actual representation to read the
differential equations and the sign on the covering kernel. -/
def pull (u : Position C S s z) (X : Action (T.G s z)) :
    S.G →* (X.V →L[ℂ] X.V) := (operators X).comp u.group.toMonoidHom

/-- Transfer (2.2) in the direction needed for an arbitrary smooth
representation. Only the class representative needs a separating dual. -/
theorem transfer (r : u.Differentiated) (f : Action.Match X (T.rep s z a))
    (ha : a ∈ T.cw s z) (hs : X.Simple) (hg : Genuine S.native.defining (u.pull X))
    {d : S.R →ₐ[ℂ] Module.End ℂ X.V} (hd : Compatible S.dirs (u.pull X) d)
    (hk : ∀ t ∈ K, ∀ x, d t x = 0) : u.Killed K a := by
  obtain ⟨q⟩ := r a ha
  have := q.poly
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  have hm (g : S.G) (x : X.V) : f.f (u.pull X g x) = u.action a g (f.f x) :=
    f.intertwines (u.group g) x
  refine ⟨⟨ha,matched_simple f hs⟩,?_,q,?_⟩
  · intro h g h1 hn v
    obtain ⟨x,rfl⟩ := f.onto v
    rw [← hm,hg h g h1 hn,map_neg]
  · intro t ht v
    obtain ⟨x,rfl⟩ := f.onto v
    rw [← hd.intertwine q.derived _ hm,hk t ht,map_zero]

end Position

end BMSZ.Theory
