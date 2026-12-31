import CombUnipotent.Theory.GoodTowerSigns

/-! # The earlier oscillator choices of a registered tower -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}

/-- Only the tensor realization of the previous oscillators matters
for a comparison on the actual row. -/
abbrev Tensors.Earlier (W : Tensors T) (C : Charts T) (L : Stages) (p : Paint xs)
    (X : Smooth (L.obj p)) : Prop :=
  L.History (fun t ↦ W.Assigned C t) p X

abbrev Tensors.Admits (W : Tensors T) (C : Charts T) (L : Stages) (domain : LiftDomain)
    (p : Paint xs) (X : Smooth (L.obj p)) : Prop :=
  domain.Accepts (fun t ↦ W.Assigned C t) L p X

variable {p : Paint xs} {X : Smooth (L.obj p)} {domain : LiftDomain}

theorem Tensors.earlier (h : RegisteredPrefix (W.bind C D) L p X) :
    W.Earlier C L p X :=
  h.mono fun h ↦ (Tensors.bound_iff.mp h).2

theorem Tensors.admits (h : RegisteredPrefix (W.bind C D) L p X) :
    W.Admits C L domain p X :=
  .of_history (Tensors.earlier h)

theorem Tensors.on_history [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (r : RegisteredPlan (W.bind C D) L)
    (p : Paint xs) : W.Admits C L domain p (r.plan.rep p) :=
  admits (r.plan.history p)

end BMSZ.Theory.GoodTower
