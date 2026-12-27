import CombUnipotent.Cartans.CosetMatch

/-! # The passage from a real Cartan parametrization to all the required character tests -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace OrbitTable
variable {G H L : Type} [Group G] [Group H] {φ : H →* G}
  {xs : DualPart} {s : Kind} {i : Branch} {z : Signs} {h : DualOrbit xs (root s)}
  (T : OrbitTable G)

def row (c : T.C) : Row G where
  W := T.ambient
  incl := T.incl
  line := ⟨T.stab c,(T.stab c).subtype,Subtype.val_injective,T.sign c⟩

theorem row_trace (c : T.C) (g : G) : (T.row c).trace g = T.term c g := rfl

/-- Real Cartan input, with the cosets for Propositions 8.1 and 8.2
specified by the six lists. In an excluded signature there are no
parameters. The sign comparison concerns only elements fixing a point. -/
def Parameters (e : G ≃* integralPair xs s) (h : DualOrbit xs (root s)) (i : Branch)
    (z : Signs) : Prop :=
  if Fits xs s z then
    ∃ π : T.C → SourceIndex s (reduced xs s z), ∀ k,
      Matched e (fun c : {c // π c = k} ↦ T.row c.val)
        (modelRow h i (reduced xs s z) k)
  else IsEmpty T.C

variable {T}

theorem Parameters.sources {e : G ≃* integralPair xs s} (hp : T.Parameters e h i z) :
    T.Sources e h i z := by
  unfold Parameters at hp
  unfold Sources
  split
  · next hf =>
    rw [ite_eq_left hf] at hp
    obtain ⟨π,hπ⟩ := hp
    refine ⟨π,fun k g ↦ ?_⟩
    have he := (hπ k).trace g
    rw [modelRow_trace] at he
    rw [sum_subtype _ (fun c ↦ show c ∈ univ.filter (fun a ↦ π a = k) ↔ π c = k by simp)]
    exact he
  · next hf => rwa [ite_eq_right hf] at hp

theorem Parameters.layout [Finite G] [Fintype L] {D : Coordinates φ xs s}
    (hp : T.Parameters D.ambient h i z) (S : Resolution G L) :
    T.Layout S (D.code S i) h i z :=
  Sources.layout h i S (D := D) hp.sources

end OrbitTable

end BMSZ.Counting.Cartans
