import CombUnipotent.Theory.FineQuaternionOuter

/-! # The spherical compact type from the two actual section spaces -/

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
open FineExterior (Picture)
variable {X : Action N} {Y : Action M} {Z : Action G} {P : Subgroup N}

/-- The inner parabolic induces the trivial line. It suffices to
identify its compact or global smooth section space. -/
structure Stages (p : Parabolic M G) (P : Subgroup N)
    (X : Action N) (Y : Action M) (Z : Action G) where
  inner : GLUnitary.FromCharacter P 1 X
  modulus : Continuous inner.split.δ
  smooth : FineSections.Smooth inner ∨ FineSections.Global inner
  geometry : Geometry p inner.K
  outer : Outer geometry X Y Z

namespace Stages
variable (u : Stages p P X Y Z) [CompactSpace p.K]
    [IsTopologicalGroup N] [T2Space N]

def picture (hP : IsClosed (P : Set N)) :
    Picture p.K.subtype ((u.geometry.Q.comap p.K.subtype).subtype.comp
      ((P.comap u.inner.K.subtype).comap u.geometry.projection).subtype) (fun _ ↦ 1) Z := by
  letI := u.geometry.compact_intersection
  let V : FineMatrix.Sections u.inner.K P 1 X :=
    ⟨u.inner,rfl,u.modulus,u.smooth⟩
  have H : Picture u.inner.K.subtype (P.comap u.inner.K.subtype).subtype (fun _ ↦ 1) X :=
    V.picture hP continuous_const
  let R := (u.geometry.square (P.comap u.inner.K.subtype)).compose
    (β := 1) H u.outer.vector continuous_subtypeVal
    u.geometry.projection_continuous continuous_const
  simpa only [MonoidHom.one_apply,mul_one] using R

variable [SecondCountableTopology p.K] [MeasurableSpace p.K] [BorelSpace p.K]

include u in
theorem spherical (B : FineExterior.Compact p.target p.K.subtype) (hP : IsClosed (P : Set N)) :
    FineExterior.Model Z B.spherical :=
  .spherical B (u.picture hP)

end Stages

end BMSZ.Theory.FineQuaternion
