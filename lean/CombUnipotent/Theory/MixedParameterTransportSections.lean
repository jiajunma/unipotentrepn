import CombUnipotent.Theory.MixedParameterParabolic

/-! # Transport of full normalized sections to the chosen representatives -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open InducedUnitary

variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]
  {X : Action G} {Y : Action H} {Z Z' : Action J}

def ordinary (P : ProductSections X Y Z) (m : Action.Match Z' Z) :
    ProductSections X Y Z' := by
  letI := P.top
  letI := P.compact
  letI := P.meas
  letI := P.opens
  letI := P.finite
  letI := P.support
  refine {
    Q := P.Q
    K := P.K
    dk := P.dk
    split := P.split
    sections := TypeAPacket.sections m P.sections
    prescribed := ?_ }
  intro v w
  obtain ⟨t,ht⟩ := P.prescribed v w
  obtain ⟨p,rfl⟩ := m.onto t
  exact ⟨p,ht⟩

theorem ordinary_group (P : ProductSections X Y Z) (m : Action.Match Z' Z) :
    (ordinary P m).Q = P.Q := rfl

variable {T : Tower} {C : Charts T} {R : Stage} {w : Signs}
  {v : Position C R .M w} {d : R.toClassicalGroup.CoverData}
  {L : A.Linear} {F : GLUnitary.Family L} {hr : L.quaternionic = false}
  {x : L.model.U} {y : C.Unip R.rows .M w} [TopologicalSpace J]

def covered (P : MetaplecticLevi.Model v d F hr x y Z) (m : Action.Match Z' Z) :
    MetaplecticLevi.Model v d F hr x y Z' where
  Q := P.Q
  K := P.K
  dk := P.dk
  split := P.split
  sections := TypeAPacket.sections m P.sections
  prescribed a b := by
    obtain ⟨t,ht⟩ := P.prescribed a b
    obtain ⟨p,rfl⟩ := m.onto t
    exact ⟨p,ht⟩

theorem covered_group (P : MetaplecticLevi.Model v d F hr x y Z) (m : Action.Match Z' Z) :
    (covered P m).Q = P.Q := rfl

end Flag

end BMSZ.Theory.MixedParameter
