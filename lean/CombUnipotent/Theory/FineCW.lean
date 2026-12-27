import CombUnipotent.Theory.FineCWTransfer
import CombUnipotent.Theory.FinePhase
import CombUnipotent.Theory.FineQuaternion

/-! # The compact regularity input for all three families from the CW representatives -/

noncomputable section

namespace BMSZ.Theory.FineCW
open BMSZ.Orbit
open FineExterior (Regular)
open Analysis.SectionTen.InductionStep
open scoped Classical

open Analysis (Kind)
open Construction
open GoodTower (Atlas SmoothCategory)
open Orthogonal (SpecialGroup Piece)
variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
    {u : Position C S s z} {a : T.A} {A : Atlas T}
variable {D : LocalData} {xs : DualPart}
open FineMatrix.Native
open Counting Counting.BlockSigns Langlands
open FinePure (Setup)

/-- In particular this supplies the field 'reg' for the quaternionic
stage, with its ordinary constant term compact subgroup. -/
theorem full_regular (A : Atlas T) (c : u.SmoothBlock D) (B : CharacterSpace S.G)
    (cw : ∀ X ∈ B.cw, inChart u X ∈ (A s z).cw)
    (K : Subgroup S.G) [CompactSpace K] :
    ∀ X ∈ B.cw, Regular K.subtype X :=
  fun _ hx ↦ atlas _ continuous_subtypeVal A c (cw _ hx)

theorem special_regular (A : Atlas T) (c : u.SmoothBlock D)
    (B : CharacterSpace (SpecialGroup S)) (cw : ∀ X ∈ B.cw, extension u X ∈ (A s z).cw)
    (K : Subgroup (SpecialGroup S)) [compact : CompactSpace K] :
    ∀ X ∈ B.cw, Regular K.subtype X :=
  fun _ hx ↦ restricted A c _ continuous_subtypeVal (cw _ hx)

/-- In the special orthogonal rows, only membership of the finite-index
induction in the full CW category needs to be checked. -/
def ordinary (A : Atlas T)
    (v : Position C S (BadGroup.kind s) (BadGroup.sign xs s)) (c : v.SmoothBlock D)
    (hs : s = .B ∨ s = .C ∨ s = .D) (B : CharacterSpace (SpecialGroup S))
    (cw : ∀ X ∈ B.cw, extension v X ∈ (A _ _).cw) : Setup B xs s :=
  Setup.ordinary v hs B (special_regular (compact := restricted_compact _) A c B cw
    (FineMatrix.Native.restricted S.toClassicalGroup).compact)

/-- The positive compact phase with finite tests uses exactly the
full group CW category of the native stage. -/
def genuine (A : Atlas T) (v : Position C S .M (BadGroup.sign xs .M)) (c : v.SmoothBlock D)
    (d : S.toClassicalGroup.CoverData)
    (α : (full S.toClassicalGroup).parabolic (Setup.positiveFrame v) (FinePure.order xs .M) →* ℂ)
    (t : FinePhase.Checks S.toClassicalGroup d (Setup.positiveFrame v) (FinePure.order xs .M) α)
    (B : CharacterSpace S.G) (cw : ∀ X ∈ B.cw, inChart v X ∈ (A _ _).cw) :
    Setup B xs .M :=
  letI : CompactSpace (full S.toClassicalGroup).compact := S.native.compact
  FinePhase.setup v d α t B (full_regular A c B cw (full S.toClassicalGroup).compact)

end BMSZ.Theory.FineCW
