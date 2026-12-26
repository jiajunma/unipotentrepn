import CombUnipotent.Cartans.Blocks

/-! # One grouping of Cartan orbits works for every primitive selection -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {G H V W : Type} [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open Continuation
variable {xs : DualPart} {s : Kind} {i : Branch} {z : Signs}
  {h : DualOrbit xs (root s)}
  {L : Type} [Fintype L] {S : Resolution G L} {φ : H →* G}

abbrev Choices (xs : DualPart) (s : Kind) := Selected (good xs s) (root s)

def table (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) (u : Choices xs s) : Blocks :=
  if Fits xs s z then
    pieces (badDiagram h) s (shapes (good xs s) (root s) u.val) i (goodBranch (good xs s)) (reduced xs s z)
  else Blocks.noTerms

def placesEquiv (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) (u : Choices xs s) :
    (table h i z u).places ≃ CellSum.summand h i z u := by
  rw [table,CellSum.summand]
  split
  · exact piecesEquiv _ _ _ _ _ _
  · exact Blocks.emptyEquiv

/-- The indices depend only on the sizes and signature. Only the label
in a block changes with the primitive selection. -/
theorem same_indices (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u v : Choices xs s) : (table h i z u).K = (table h i z v).K := by
  unfold table
  split
  · cases s <;> rfl
  · rfl

abbrev indices (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) :=
  (table h i z (trivialSelection _ _)).K

def identifyIndex (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) (u : Choices xs s) :
    indices h i z ≃ (table h i z u).K :=
  Equiv.cast (same_indices h i z (trivialSelection _ _) u)

namespace OrbitTable
variable (Y : OrbitTable G)

/-- Pointwise character data in the charts of Propositions 8.1 and 8.2.
The map from cross-action orbits to block indices is fixed once. -/
def Layout (S : Resolution G L) (code : L → Symbols.Labels)
    (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) : Prop :=
  ∃ π : Y.C → indices h i z, ∀ l u, code l = parameter h i u →
    Y.Fit (table h i z u) (identifyIndex h i z u ∘ π) (S.action l)

theorem comparison {ρ : Representation ℂ G V}
    (T : Catalogue S φ h i) (hs : Y.Standard ρ) (hm : Y.Layout S T.code h i z) :
    T.CartanAt ρ z := by
  obtain ⟨π,hπ⟩ := hm
  intro l u he
  exact (Y.multiplicity (identifyIndex h i z u ∘ π) hs (hπ l u he)).trans
    (Nat.card_congr (placesEquiv h i z u))

theorem no_orbits {code : L → Symbols.Labels} (hm : Y.Layout S code h i z)
    (hf : ¬Fits xs s z) : IsEmpty Y.C := by
  obtain ⟨π,_⟩ := hm
  refine ⟨fun c ↦ ?_⟩
  have he := π c
  rw [indices,table,ite_eq_right hf] at he
  exact Empty.elim he

end OrbitTable

end BMSZ.Counting.Cartans
