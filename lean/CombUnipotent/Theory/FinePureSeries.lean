import CombUnipotent.Theory.FinePureSetup
import CombUnipotent.Theory.PrincipalSplit

/-! # The principal chart and its quotient at the same real parameter -/

noncomputable section

namespace BMSZ.Theory.FinePure
open BMSZ.Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
open Counting Counting.BlockSigns
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : CharacterSpace G}
    {xs : DualPart} {s : Analysis.Kind} {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G}
variable {D : LocalData} {I : Type} {b : A.Block I} {t : Setup A xs s}

/-- The two actions in the given section realization with their
actual shared coordinates. The chart only concerns the full series. -/
structure Split (t : Setup A xs s) (c : b.Chart D)
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) (Z : Action G) where
  full : Action G
  member : full ∈ c.objects
  stages : GLPrincipal.Stages h a full Z
  geometry : FineMaximal.Geometry t.model t.frame t.order t.twist.phase stages

namespace Split
variable {c : b.Chart D} (d : Split t c h a Z)

def series : CharacterSpace.SplitSeries D b t.family h a Z where
  chart := c
  full := d.full
  inBlock := d.member
  picture := (t.models d.geometry).1
  stages := d.stages

include d in
theorem picture : FineExterior.Model Z t.family :=
  (t.models d.geometry).2

end Split

end BMSZ.Theory.FinePure
