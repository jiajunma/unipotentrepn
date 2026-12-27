import CombUnipotent.Cartans.Selected

/-! # The six inducing lists independently of all primitive pairs -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

/-- The discrete Cartan parameters depend only on the series and the
residual signature. Rank compatibility is imposed in the source trace. -/
def SourceIndex (s : Kind) (w : Signs) : Type :=
  match s with
  | .B => Sizes .absent (badRows .B) ×
      ({k : Parameters .Bplus // classicalSign .Bplus k = w} ⊕
       {k : Parameters .Bplus // classicalSign .Bminus k = w})
  | .C => Sizes .absent (badRows .C) × {k : Parameters .C // classicalSign .C k = w}
  | .M => Sizes .absent (badRows .M) × {k : Parameters .M // classicalSign .M k = w}
  | .D => Sizes .absent (badRows .D) × {k : Parameters .D // classicalSign .D k = w}
  | .Cstar => {k : Sizes (.same true) .absent // signStarC k = w}
  | .Dstar => {k : Sizes (.across false) .absent // signStarD k = w}

theorem index_eq (μ : YoungDiagram) (s : Kind) (p : Pair) (i j : Branch) (w : Signs) :
    SourceIndex s w = (pieces μ s p i j w).K := by
  cases s <;> rfl

variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s)) (i : Branch)
variable (w : Signs)

abbrev bSource (k : Parameters .Bplus) := BSource k.1 k.2.2 k.2.1.1 k.2.1.2
abbrev badSource (s : Kind) := inducing .absent (badRows s)

abbrev integralPair (xs : DualPart) (s : Kind) :=
  factorGroup (Bpart xs s) × factorGroup (Gpart xs s)

/-- The sources in Propositions 8.1 and 8.2, combined as in Corollary 6.15.
No simple representation occurs in the definition. -/
def sources : SourceIndex s w → integralPair xs s → ℂ := by
  cases s with
  | B =>
    exact fun k ↦ external (sourceTrace _ (badSource .B k.1))
      (sourceTrace _ (Sum.elim (fun x ↦ bSource x.val) (fun x ↦ bSource x.val) k.2))
  | C =>
    exact fun k ↦ external (sourceTrace _ (badSource .C k.1))
      (sourceTrace _ (datum .C k.2.val))
  | M =>
    exact fun k ↦ external (sourceTrace _ (badSource .M k.1))
      (sourceTrace _ (datum .M k.2.val))
  | D =>
    exact fun k ↦ external (sourceTrace _ (badSource .D k.1))
      (sourceTrace _ (datum .D k.2.val))
  | Cstar =>
    exact fun k ↦ symplecticTrace (P := Bad.half (badDiagram h) true)
      (left_rank h) rfl (changed xs .Cstar i) rfl (cDatum k.val)
  | Dstar =>
    exact fun k ↦ orthogonalTrace (P := Bad.half (badDiagram h) true)
      (left_rank h) rfl (changed xs .Dstar i) rfl k.val.1 k.val.2.1

def FitsSource (u : Choices xs s) (k : SourceIndex s w) : Prop :=
    Matches (selectedRep h i u) (sources h i w k)
      ((pieces (badDiagram h) s (rightPair u) i (goodBranch (good xs s)) w).entry
        (cast (index_eq _ _ _ _ _ _) k))

private theorem source_B (h : DualOrbit xs (root .B)) (u : Choices xs .B)
    (k : SourceIndex .B w) : FitsSource h i w u k := by
  unfold FitsSource
  obtain ⟨b,k⟩ := k
  cases k with
  | inl y | inr y =>
    exact (full_match (left_rank h) rfl _ i (badSource .B b)).product
      (full_match (right_rank h u) rfl false _ (bSource y.val))

private theorem source_C (h : DualOrbit xs (root .C)) (u : Choices xs .C)
    (k : SourceIndex .C w) : FitsSource h i w u k := by
  unfold FitsSource
  exact (diag_match (P := Bad.half (badDiagram h) true) (left_rank h) rfl _ i
    (badSource .C k.1)).product (full_match (right_rank h u) rfl false _ (datum .C k.2.val))

private theorem source_M (h : DualOrbit xs (root .M)) (u : Choices xs .M)
    (k : SourceIndex .M w) : FitsSource h i w u k := by
  unfold FitsSource
  exact (full_match (left_rank h) rfl _ i (badSource .M k.1)).product
    (restricted_match (right_rank h u) rfl false _ (datum .M k.2.val))

private theorem source_D (h : DualOrbit xs (root .D)) (u : Choices xs .D)
    (k : SourceIndex .D w) : FitsSource h i w u k := by
  unfold FitsSource
  exact (diag_match (P := Bad.half (badDiagram h) true) (left_rank h) rfl _ i
    (badSource .D k.1)).product (restricted_match (right_rank h u) rfl false _ (datum .D k.2.val))

private theorem source_Cstar (h : DualOrbit xs (root .Cstar)) (u : Choices xs .Cstar)
    (k : SourceIndex .Cstar w) : FitsSource h i w u k := by
  unfold FitsSource
  have ht := symplectic_match (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Cstar i) (right_rank h u) rfl i (goodBranch (good xs .Cstar)) (cDatum k.val)
  exact ht

private theorem entry_Dstar (μ : YoungDiagram) (q : Pair) (i j : Branch)
    (k : SourceIndex .Dstar w) :
    (pieces μ .Dstar q i j w).entry (cast (index_eq _ _ _ _ _ _) k) =
      orthogonal (dPartition μ) i q.1 q.2 k.val.1 k.val.2.1 := by
  unfold pieces
  simp only [dStar,Blocks.atSigns]
  exact congrArg₂ (orthogonal (dPartition μ) i q.1 q.2) rfl rfl

private theorem source_Dstar (h : DualOrbit xs (root .Dstar)) (u : Choices xs .Dstar)
    (k : SourceIndex .Dstar w) : FitsSource h i w u k := by
  unfold FitsSource
  rw [entry_Dstar]
  have ht := orthogonal_match (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Dstar i) (right_rank h u) rfl (good_D_off h u)
    i (goodBranch (good xs .Dstar)) k.val.1 k.val.2.1
  exact ht

/-- One and the same source character works for every primitive selection. -/
theorem sources_match (u : Choices xs s) (k : SourceIndex s w) :
    Matches (selectedRep h i u) (sources h i w k)
      ((pieces (badDiagram h) s (rightPair u) i (goodBranch (good xs s)) w).entry
        (cast (index_eq _ _ _ _ _ _) k)) := by
  change FitsSource h i w u k
  cases s with
  | B => exact source_B i w h u k
  | C => exact source_C i w h u k
  | M => exact source_M i w h u k
  | D => exact source_D i w h u k
  | Cstar => exact source_Cstar i w h u k
  | Dstar => exact source_Dstar i w h u k

end BMSZ.Counting.Cartans
