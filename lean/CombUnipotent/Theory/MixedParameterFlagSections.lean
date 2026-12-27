import CombUnipotent.Theory.MixedParameterCoveredFlag

/-! # Normalized sections before indexing in the smooth category -/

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

variable {T : Tower} {C : Charts T} {S : Stage} {z w : Signs}
  {L : A.Linear} {F : GLUnitary.Family L} {x : L.model.U} {y : T.A}

/-- The ordinary and covered models both use the preimage of the
stabilizer of A. The residual metaplectic chart has the good rows. -/
inductive AtFlag (C : Charts T) (S : Stage) (A : Submodule ℂ S.V) (z w : Signs)
    (F : GLUnitary.Family L) (x : L.model.U) (y : T.A) :
    {s : Kind} → Position C S s z → Action (T.G s z) → Prop where
  | plain {s : Kind} {u : Position C S s z} {Z : Action (T.G s z)} (hs : s ≠ .M)
      (P : ProductSections (F.rep x) (T.rep s w y) Z) (group : P.Q = parabolic u A) :
      AtFlag C S A z w F x y u Z
  | metaplectic {u : Position C S .M z} {Z : Action (T.G .M z)}
      (c : S.toClassicalGroup.CoverData) {R : Stage} (v : Position C R .M w)
      (d : R.toClassicalGroup.CoverData) (rows : R.rows = good S.rows .M)
      (hr : L.quaternionic = false) (hy : C.Belongs R.rows .M w y)
      [TopologicalSpace (T.G .M z)] (P : MetaplecticLevi.Model v d F hr x ⟨y,hy⟩ Z)
      (e : AboveFlag u A P) : AtFlag C S A z w F x y u Z

variable {s : Kind} {u : Position C S s z} {Z : Action (T.G s z)} {A : Submodule ℂ S.V}

theorem AtFlag.transfer (h : AtFlag C S A z w F x y u Z) {i : T.A}
    (m : Action.Match (T.rep s z i) Z) : SectionInduction C S z w F x y i u := by
  cases h with
  | plain hs P _ => exact .ordinary hs (ordinary P m)
  | metaplectic c v d _ hr hy P e =>
    exact .metaplectic c v d hr hy (covered P m) (e.transport m)

end Flag

end BMSZ.Theory.MixedParameter
