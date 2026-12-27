import CombUnipotent.Theory.GoodParameterInvariant

/-! # Infinitesimal characters and associated-variety cuts under isomorphisms -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.SectionTen

variable {D : LocalData} {S : Stage} {T : Tower} {C : Charts T}
  {s : Kind} {z : Signs} {u : Position C S s z} {x : T.A} (q : u.Regular x)
  {Y : Action (T.G s z)} (i : Action.Match Y (T.rep s z x))
  {d : S.R →ₐ[ℂ] Module.End ℂ Y.V} (e : Compatible S.dirs (u.pull Y) d)

include i e

theorem sameIdeal : Annihilator.ideal d = Annihilator.ideal q.d := by
  have := q.poly
  have : SeparatingDual ℂ (T.rep s z x).V := Moment.separating
  have hi (g : S.G) (v : Y.V) : i.f (u.pull Y g v) = u.action x g (i.f v) :=
    i.intertwines (u.group g) v
  have he := e.intertwine q.derived i.f hi
  ext r
  rw [Annihilator.mem,Annihilator.mem]
  constructor
  · intro h v
    obtain ⟨v,rfl⟩ := i.onto v
    rw [← he,h,map_zero]
  intro h v
  apply i.top.injective
  rw [he,h,map_zero]

theorem samePoint (P : Central.Parameters D S) :
    Infinitesimal d S.center.incl (S.center.character S.rows) ↔
      Infinitesimal q.d S.center.incl (S.center.character S.rows) := by
  rw [← equations P,← equations P,sameIdeal q i e]

end BMSZ.Theory.GoodParameter
