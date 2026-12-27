import CombUnipotent.Theory.FineQuaternionGeometry

/-! # The ordinary normalized stage in the coordinates of its constant term -/

noncomputable section

namespace BMSZ.Theory.FineQuaternion
open BMSZ.Orbit
open FineSections (toParabolic)
open GoodUnitary (Slots)
open CharacterSpace
open scoped Classical

variable {G M N : Type} [Group G] [Group M] [Group N]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace N]
    {p : Parabolic M G} {W : Subgroup N}
open Analysis.OpenCell.Compact
open InducedUnitary

attribute [local instance] Parabolic.measK
variable {d : Geometry p W} {X : Action N} {Y : Action M} {Z : Action G}

/-- The outer normalized model of the action used in the transfer.
The source identification is an ordinary topological intertwiner
before parabolic induction. -/
structure Outer (d : Geometry p W) (X : Action N) (Y : Action M) (Z : Action G) where
  source : Action.Match Y (Langlands.pull d.coord.toMonoidHom X)
  split : Decomposition d.Q p.dk
  modulus : Continuous split.δ
  sections : Sections split Y Z
  projection : ∀ q, d.coord (sections.levi q) = d.levi q
  directions : Set (ℝ → p.K)
  valid : ∀ f ∈ directions, Direction f
  smooth : SmoothInduction.CompactSections sections directions

namespace Outer
variable (u : Outer d X Y Z) [CompactSpace p.K]

def change : Y.V ≃L[ℂ] X.V := GoodTower.equivalence u.source

omit [IsTopologicalGroup G] [CompactSpace p.K] in
theorem coordinates : FineStage.Coordinates X d.levi 1 u.sections u.change := by
  intro q v
  rw [MonoidHom.one_apply,one_smul,← u.projection]
  exact u.source.intertwines _ v

def vector : FineStage.Vector p.K.subtype (d.Q.comap p.K.subtype).subtype
    (W.subtype.comp d.projection) 1 X Z :=
  letI := d.compact_intersection
  FineStage.vector X d.levi 1 u.sections u.change u.coordinates u.modulus u.valid u.smooth

end Outer

end BMSZ.Theory.FineQuaternion
