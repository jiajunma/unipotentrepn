import CombUnipotent.Theory.PrincipalModels

/-! # Reading pure induction by restriction along a single coset -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation

namespace Langlands
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {b : BadModel D h L} {I : Type} {w : L.model.U → I →₀ ℕ}
    {G M J : Type} [Group G] [Group M]
    {r : SmallStandards D q J M G}
open CharacterSpace
open Orthogonal
open SmoothInduction
local notation "alt" => BadGroup.kind s
local notation "sig" => BadGroup.sign xs s
local notation "brows" => BadGroup.rows xs s

namespace PureSections
variable (a : PureSections C b r)

/-- A single inducing orbit on the connected group. In particular the
subgroup can be the identity on the full group. -/
structure Direct (a : PureSections C b r) where
  i : G →* T.G alt sig
  member : ∀ y ∈ T.cw alt sig, pull i (T.rep alt sig y) ∈ r.p.target.cw
  closed : r.p.target.ClosedUnderSubobjects
  piece : ∀ y : C.Unip brows alt sig, ∃ j ∈ a.packet,
    Nonempty (Action.Match (pull i (T.rep alt sig y.val)) (r.bad.π j))
  induced : ∀ x, Nonempty (Action.Match
    (pull i (T.rep alt sig (a.family.ind (x,a.unit)))) (a.ind x))

def direct (d : Direct a) (len : r.p.target.category.FiniteLength) : PureModels C b r where
  toPureSections := a
  read := ⟨d.i,d.member,d.closed,LinearMap.id⟩
  restricts y := by
    obtain ⟨j,hj,⟨m⟩⟩ := d.piece y
    refine ⟨Finsupp.single j 1,?_,fun i hi ↦ ?_⟩
    · rw [r.bad.single,one_smul]
      exact trace_match r.tgt d.closed (d.member _ y.property.irr.1) (r.bad.member _) m
    exact Finsupp.single_eq_of_ne (fun e ↦ hi (e ▸ hj))
  compare x := by
    obtain ⟨w,hw⟩ := a.series len x
    exact trace_match r.tgt d.closed (d.member _ (a.family.cw _)) hw.member (d.induced x).some

end PureSections
end Langlands

end BMSZ.Theory
