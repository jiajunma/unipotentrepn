import CombUnipotent.Theory.GoodTowerCharacters
import CombUnipotent.Theory.GoodTowerSeed
import CombUnipotent.Theory.GoodTowerSmall

/-! # The six comparison recursions from a common smooth category -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} [LocalAssumptions D] {L : Stages}
  (r : RegisteredPlan (W.bind C D) L) (f : TowerForms r.plan C)
  (d : Components C A) (l : Lines A C) (h : W.ZeroSpace C)

/-- The origin and comparison maps are constructed from the same choices
of models used by the analytic induction. -/
def comparison : TowerPlan r.plan C where
  forms := f
  chars := d.rows
  origin p := (initial l f p).choose
  line p := (initial l f p).choose_spec
  tensor p a ha := W.model _ _ _ (Tensors.realize r f h p) (f.pairs p) a ha

def construction (ht : T.FromPairs D) (hc : C.models ⊆ D.cycleStages) :
    ConstructionModel (W.bind C D) C :=
  ⟨L,r,by
    obtain ⟨M,k,registered,e⟩ := ht
    exact ⟨M,k,⟨registered.categories,registered.pairs⟩,e⟩,
    hc,comparison r f d l h⟩

end BMSZ.Theory.GoodTower
