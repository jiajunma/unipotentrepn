import CombUnipotent.Theory.MixedParameterTransportSections

/-! # The covered Levi on the same matrix stabilizer -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag

open MetaplecticLevi

variable {T : Tower} {C : Charts T} {S R : Stage} {z w : Signs}
  {u : Position C S .M z} {v : Position C R .M w} {d : R.toClassicalGroup.CoverData}
  {L : A.Linear} {F : GLUnitary.Family L} {hr : L.quaternionic = false}
  {x : L.model.U} {y : C.Unip R.rows .M w} [TopologicalSpace (T.G .M z)]
  {Z : Action (T.G .M z)} {A : Submodule ℂ S.V}

/-- Coordinates on the pullback of the linear Levi extension along
the parabolic of the actual isotropic space. -/
structure AboveFlag (u : Position C S .M z) (A : Submodule ℂ S.V)
    (P : Model v d F hr x y Z) where
  group : P.Q = parabolic u A
  linear : stabilizer S A →* LinearLevi R L.rows
  levi : P.Q →* MetaplecticLevi.Levi v d L.rows
  coord : ∀ q, P.sections.levi q = levi q
  over : ∀ q : P.Q, forget v d L.rows (levi q) =
    linear ⟨projection u q.val,by
      change q.val ∈ parabolic u A
      rw [← group]
      exact q.property⟩
  injective : Function.Injective (fun q : P.Q ↦ (projection u q.val,levi q))

variable {P : Model v d F hr x y Z} (e : AboveFlag u A P)

def AboveFlag.transport {i : T.A} (m : Action.Match (T.rep .M z i) Z) :
    MetaplecticLevi.Above u (covered P m) where
  base := stabilizer S A
  preimage g := by
    rw [covered_group,e.group]
    rfl
  linear := e.linear
  levi := e.levi
  coord := e.coord
  over := e.over
  injective := e.injective

include e in
theorem AboveFlag.deck_acts {i : T.A} (m : Action.Match (T.rep .M z i) Z)
    (c : S.toClassicalGroup.CoverData) (x : (T.rep .M z i).V) :
    (T.rep .M z i).act (MetaplecticLevi.residual u c) x = -x :=
  (covered P m).genuine _ (residual_central u c) (residual_square u c)
    ((e.transport m).deck_levi c) x

end Flag

end BMSZ.Theory.MixedParameter
