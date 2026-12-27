import CombUnipotent.Theory.FinePureSetup
import CombUnipotent.Theory.PrincipalModels

/-! # The fixed geometric data at the actual signatures of Counting (6.19) -/

noncomputable section

namespace BMSZ.Theory.FinePure
open BMSZ.Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
open Counting Counting.BlockSigns
open scoped Classical

open Analysis (Kind)
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands CharacterSpace
open FineMatrix.Native

variable {T : Tower} {C : Charts T} {S : Stage} {xs : DualPart} {s : Kind}

/-- Fix the indexing of the isotropic flag once, before sorting
the individual inducing parameters in the minimal series. -/
def order (xs : DualPart) (s : Kind) : Fin (nb xs s) ≃ Slots (bad xs s) :=
  (Fintype.equivFinOfCardEq (GoodUnitary.rank (bad xs s))).symm

theorem special_eq (S : Stage) : special S.toClassicalGroup = Orthogonal.SpecialGroup S := rfl

namespace Setup

variable (v : Position C S (BadGroup.kind s) (BadGroup.sign xs s))

include v in
theorem signature : S.sig.p = nb xs s ∧ S.sig.q = nb xs s + if s = .B then 1 else 0 :=
  let H := v.sign.trans (BadGroup.sign_eq xs s)
  ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩

/-- In rows B, C and D take the determinant kernel in the prescribed
orthogonal group. In particular C uses the split even orthogonal model. -/
def ordinary (hs : s = .B ∨ s = .C ∨ s = .D)
    (A : CharacterSpace (Orthogonal.SpecialGroup S))
    (reg : ∀ X ∈ A.cw, FineExterior.Regular (restricted S.toClassicalGroup).compact.subtype X) :
    Setup A xs s where
  V := S.V
  space := S.space
  model := restricted S.toClassicalGroup
  frame := FineMatrix.Native.orthogonal S.toClassicalGroup (by
    rw [v.kind]
    rcases hs with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl) (signature v).1 (signature v).2
  order := FinePure.order xs s
  twist := .ordinary
  hc := restricted_coefficients _
  compact := restricted_compact _
  count := by
    let : SecondCountableTopology (Orthogonal.SpecialGroup S) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  reg := reg

variable (vM : Position C S .M (BadGroup.sign xs .M))

/-- The positive symplectic frame from the given stage. -/
def positiveFrame : Frame S.space (nb xs .M) :=
  symplectic S.toClassicalGroup (.inl vM.kind)
    (signature (s := .M) vM).1 (signature (s := .M) vM).2

/-- Row M uses the genuine compact character on the actual covering
group. The lift specifies the phase of (2.6) on the outer parabolic. -/
def cover (d : S.toClassicalGroup.CoverData)
    (u : (full S.toClassicalGroup).Lift (positiveFrame vM) (FinePure.order xs .M)
      (character S.toClassicalGroup d))
    (A : CharacterSpace S.G)
    (reg : ∀ X ∈ A.cw, FineExterior.Regular (full S.toClassicalGroup).compact.subtype X) :
    Setup A xs .M where
  V := S.V
  space := S.space
  model := full S.toClassicalGroup
  frame := positiveFrame vM
  order := FinePure.order xs .M
  twist := .genuine u (half _ d vM.kind
    (signature (s := .M) vM).1 (signature (s := .M) vM).2) (character_continuous _ d vM.kind)
  hc := full_coefficients _
  compact := S.native.compact
  count := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  reg := reg

end Setup

end BMSZ.Theory.FinePure
