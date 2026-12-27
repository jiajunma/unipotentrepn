import CombUnipotent.Theory.InductionCenter
import CombUnipotent.Theory.GeneralLinearDeckSections

/-! # The deck character from the pullback of the matrix parabolic -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.Symplectic.Two
open Analysis (CompletedTensor pureTensor)
open MeasureTheory Topology

variable {T : Tower} {C : Charts T} {z w : Signs} {S R : Stage}
  {L : A.Linear} {F : GLUnitary.Family L} {x : L.model.U} {i : T.A}

namespace MetaplecticLevi

variable (u : Position C S .M z) (v : Position C R .M w)
  {d : R.toClassicalGroup.CoverData}
  {hr : L.quaternionic = false} {y : C.Unip R.rows .M w}

def projection : T.G .M z →* S.native.defining.space.realGroup :=
  S.native.defining.data.rep.comp u.group.symm.toMonoidHom

theorem projection_deck (c : S.toClassicalGroup.CoverData) :
    projection u (residual u c) = 1 := by
  change S.native.defining.data.rep (u.group.symm (u.group _)) = 1
  rw [u.group.symm_apply_apply,stageDeck_kernel]

variable {v} [TopologicalSpace (T.G .M z)]

/-- The parabolic is the inverse image of the matrix parabolic.
Its matrix coordinate and its covered Levi coordinate separate points,
as in the pullback description of the extension. -/
structure Above (u : Position C S .M z)
    (P : Model v d F hr x y (T.rep .M z i)) where
  base : Subgroup S.native.defining.space.realGroup
  preimage : ∀ g, g ∈ P.Q ↔ projection u g ∈ base
  linear : base →* LinearLevi R L.rows
  levi : P.Q →* Levi v d L.rows
  coord : ∀ q, P.sections.levi q = levi q
  over : ∀ q : P.Q, forget v d L.rows (levi q) =
    linear ⟨projection u q.val,(preimage q.val).mp q.property⟩
  injective : Function.Injective (fun q : P.Q ↦ (projection u q.val,levi q))

namespace Above
variable {u} {P : Model v d F hr x y (T.rep .M z i)}
  (A : Above u P) (c : S.toClassicalGroup.CoverData)

include A in
theorem deck_mem : residual u c ∈ P.Q :=
  (A.preimage _).mpr (by rw [projection_deck]; exact A.base.one_mem)

theorem deck_levi : P.sections.levi ⟨residual u c,A.deck_mem c⟩ = epsilon v d L.rows := by
  let q : P.Q := ⟨residual u c,A.deck_mem c⟩
  have h₀ : projection u q.val = 1 := projection_deck u c
  have h₁ : forget v d L.rows (A.levi q) = 1 := by
    rw [A.over,show (⟨projection u q.val,_⟩ : A.base) = 1 from Subtype.ext h₀,map_one]
  rw [A.coord]
  rcases (forget_kernel v d _ _).mp h₁ with he|he
  · have hq : q = 1 := A.injective (Prod.ext (h₀.trans (map_one _).symm) (he.trans (map_one _).symm))
    exact (residual_ne u c (congrArg Subtype.val hq)).elim
  · exact he

include A c in
theorem genuine : Genuine S.native.defining (u.action i) := by
  intro _ g hg hn t
  have h : g = stageDeck c u.kind := (unique_deck c u.kind).unique ⟨hg,hn⟩
    ⟨stageDeck_kernel _ _,stageDeck_ne _ _⟩
  rw [h]
  exact P.genuine _ (residual_central u c) (residual_square u c) (A.deck_levi c) t

end Above
end MetaplecticLevi

end BMSZ.Theory
