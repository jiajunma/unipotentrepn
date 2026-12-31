import CombUnipotent.Theory.MixedParameterLevi

/-! # A single bounded theorem for all choices of the local signs -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen Analysis.QuotientDual

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} (b : Catalog D M) (k : Key)

/-- The sign of a central extension does not enter the bounded
annihilator theorem. The cycle assignment is the same for both signs. -/
def OnGroup : Prop :=
  ∀ x ∈ M.valid k.s k.z, let X := M.rep k.s k.z x
    X.Simple → Genuine (model b k).base.native.defining (pull b k X) →
    (∃ v, (stage b k false).cycles.has (pull b k X) v) →
    ∀ d : (model b k).R →ₐ[ℂ] Module.End ℂ X.V,
      Compatible (model b k).dirs (pull b k X) d →
      Infinitesimal d (model b k).center.incl ((model b k).center.character k.xs) →
      (core b k : Set (model b k).R) ⊆
        algebraicAnn (model b k).base.native.K.subtype (pull b k X) d

variable (r : M.Registered) (f : Key → Bool)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem in_chart (p : OnGroup b k) : StableBound b r f k := by
  intro x q hb hi
  have e := p x hi.1 hi.2
  rw [← action_eq b k r f x] at e
  rw [stable_eq]
  exact e hb.genuine hb.bounded q.d q.derived hb.central

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
include a in
theorem on_group (p : StableBound b r f k) : OnGroup b k := by
  intro x hx
  dsimp only
  rw [← action_eq b k r f x]
  intro hs hg hv d hd hc
  obtain ⟨q⟩ := (category b r f a).differentiated (position b r f k) x hx
  have := q.poly
  have : SeparatingDual ℂ ((M.tower r.stable).rep k.s k.z x).V := Analysis.SectionTen.Moment.separating
  have eq := q.derived.unique hd
  have he := p q ⟨hg,by rw [eq]; exact hc,hv⟩ ⟨hx,hs⟩
  rw [stable_eq,eq] at he
  exact he

variable {b k} (o : Oriented b)

def of_local {L : A.Linear} (v : SectionData b r o.selector k L)
    (p : OnGroup b k) : Sections b r o.selector k L :=
  .of_stable v (o.second k r a) (in_chart b k r o.selector p)

include a o in
theorem exterior (hn : ¬Fits k.xs k.s k.z)
    (t : Boundary (scope b r) k ((charts b r o.selector).Unip k.xs k.s k.z)) :
    IsEmpty (Paper.Classes (intrinsic b k)) ∧ Construction.count? k.xs k.s k.z = some 0 := by
  obtain ⟨he,hc⟩ := t.missing hn
  exact ⟨⟨fun x ↦ he.false ((equivalence b r o.selector k a (o.second k r a)).symm x)⟩,hc⟩

end BMSZ.Theory.MixedParameter
