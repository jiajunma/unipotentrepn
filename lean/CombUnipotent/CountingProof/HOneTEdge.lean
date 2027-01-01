import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWArrow
import CombUnipotent.CountingProof.HOneTSimple

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Transport a witnessing element of the full product. -/
theorem transport_simple_edge [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) (h : Wall.edge (doubleAction W) (simpleBasis cs hb) i j) :
    Wall.edge (doubleAction W') (simpleBasis cs' hb') (e i) (e j) := by
  apply (simple_edge_iff cs' hb' (e i) (e j)).2
  obtain ⟨p, hp⟩ := (simple_edge_iff cs hb i j).1 h
  refine ⟨(e p.1, e p.2), ?_⟩
  rw [transport_simple_entry cs cs' e f hs hb hb' p i j]
  exact hp

end BMSZ.Counting.Hecke
