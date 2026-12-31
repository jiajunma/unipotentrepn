import CombUnipotent.Theory.DistributionCoordinates

/-! # Isomorphism invariance from character additivity on smooth objects -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open UnitaryLift (ShortExact)

namespace CharacterSpace
variable {D : LocalData}
    [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G H : Type} [Group G] [Group H]
  {X : CharacterSpace G} {T : Tower} {s : Kind} {z : Signs} {I : Type}

def nullAction (G : Type) [Group G] : Action G where
  V := ↥(⊥ : Submodule ℂ ℂ)
  act := Representation.trivial ℂ G _
  cont _ := continuous_id

theorem null_v (G : Type) [Group G] : Subsingleton (nullAction G).V := by
  change Subsingleton ↥(⊥ : Submodule ℂ ℂ)
  infer_instance

def ofMatch {U V : Action G} (m : Action.Match U V) :
    ShortExact (nullAction G) U V where
  i := 0
  q := m.f
  inc g v := by simp
  proj := m.intertwines
  closed := by
    let := null_v G
    exact (ContinuousLinearMap.continuous (0 : (nullAction G).V →L[ℂ] U.V)).isClosedEmbedding
      (Function.injective_of_subsingleton _)
  openMap := (GoodTower.equivalence m).toHomeomorph.isOpenMap
  onto := m.onto
  exactness := by
    rw [LinearMap.ker_eq_bot.mpr (show Function.Injective m.f.toLinearMap from m.top.injective)]
    exact LinearMap.range_zero.symm

theorem trace_match (hx : X ∈ D.characters G)
    (hc : ∀ {U V W : Action G}, ShortExact U V W → V ∈ X.cw → U ∈ X.cw)
    {U V : Action G} (hu : U ∈ X.cw) (hv : V ∈ X.cw) (m : Action.Match U V) :
    X.trace U = X.trace V := by
  have hz := hc (ofMatch m) hu
  have h := hCharacterAdditive.out X hx
  rw [h.2 _ hz _ hu _ hv (ofMatch m),h.1 _ hz (null_v G),zero_add]

end CharacterSpace

end BMSZ.Theory
