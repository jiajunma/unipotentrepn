import CombUnipotent.Howe.PairedDuality
import CombUnipotent.Howe.SmoothDuality
import CombUnipotent.Theory.MixedParameterFlagRight

/-!
# The paired graph on the labels of the real tower

A paired occurrence concerns continuous intertwiners on the product,
without a choice of contragredient. Transporting both factors to the
tower representatives preserves this condition.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open InducedUnitary

variable {P : Pair} {X U : Action P.source.G} {Y Z : Action P.target.G}

theorem Paired.transport (h : P.Paired X Y) (hu : U ∈ P.source.cw) (hz : Z ∈ P.target.cw)
    (s : Action.Match X U) (t : Action.Match Y Z) : P.Paired U Z := by
  obtain ⟨_,sx,_,sy,f,hf,w,hw⟩ := h
  let k := TypeAPacket.compose (Langlands.product t X) (MixedParameter.Flag.rightProduct s Z)
  refine ⟨hu,TypeAPacket.matched_simple s sx,hz,TypeAPacket.matched_simple t sy,k.f.comp f,?_,w,?_⟩
  · intro g v
    rw [ContinuousLinearMap.comp_apply,hf,k.intertwines]
    rfl
  exact fun e ↦ hw (k.top.injective (e.trans (map_zero k.f).symm))

end BMSZ.Theory.GoodCoinvariant.Pair

namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open scoped Classical

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)

def paired (x y : Index) : Prop :=
  x ∈ (tower P).cw s.dual w ∧ y ∈ (tower P).cw s z ∧
    (P h).howePair.Paired ((tower P).rep s.dual w x) ((tower P).rep s z y)

theorem paired_iff {X : Action (groupAt s.dual w).G} {Y : Action (groupAt s z).G}
    (hx : CasselmanWallach (cover s.dual w) (operators X))
    (hy : CasselmanWallach (cover s z) (operators Y)) :
    paired P h (tag s.dual w (label X)) (tag s z (label Y)) ↔
      (P h).howePair.Paired X Y := by
  have ha := tagged P hx
  have hb := tagged P hy
  constructor
  · exact fun e ↦ e.2.2.transport hx hy (TypeAPacket.inverse (chosen P hx))
      (TypeAPacket.inverse (chosen P hy))
  exact fun e ↦ ⟨ha,hb,e.transport ((atlas s.dual w).member _ ha) ((atlas s z).member _ hb)
    (chosen P hx) (chosen P hy)⟩

theorem paired_target_unique {x y v : Index} (a : paired P h x y) (b : paired P h x v) :
    y = v := by
  obtain ⟨i,hi⟩ := (P h).paired_target a.2.2 b.2.2
  exact (atlas s z).separate y a.2.1 v b.2.1 ⟨matchOfEquiv i hi⟩

theorem paired_source_unique {x u y : Index} (a : paired P h x y) (b : paired P h u y) :
    x = u := by
  obtain ⟨i,hi⟩ := (P h).paired_source a.2.2 b.2.2
  exact (atlas s.dual w).separate x a.1 u b.1 ⟨matchOfEquiv i hi⟩

def pairedSources : Set Index := {x | ∃ y, paired P h x y}

def pairedTargets : Set Index := {y | ∃ x, paired P h x y}

def pairedGraph : pairedSources P h ≃ pairedTargets P h where
  toFun x := ⟨x.prop.choose,x.val,x.prop.choose_spec⟩
  invFun y := ⟨y.prop.choose,y.val,y.prop.choose_spec⟩
  left_inv x := Subtype.ext (paired_source_unique P h
    (show ∃ u, paired P h u x.prop.choose from ⟨x.val,x.prop.choose_spec⟩).choose_spec
    x.prop.choose_spec)
  right_inv y := Subtype.ext (paired_target_unique P h
    (show ∃ v, paired P h y.prop.choose v from ⟨y.val,y.prop.choose_spec⟩).choose_spec
    y.prop.choose_spec)

theorem pairedGraph_iff (x : pairedSources P h) (y : pairedTargets P h) :
    pairedGraph P h x = y ↔ paired P h x.val y.val := by
  constructor
  · rintro rfl
    exact x.prop.choose_spec
  exact fun e ↦ Subtype.ext (paired_target_unique P h x.prop.choose_spec e)

end BMSZ.Howe.SmoothTower
