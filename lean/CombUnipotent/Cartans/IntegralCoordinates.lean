import CombUnipotent.Cartans.IntegralList

/-! # The integral group acts transitively on every listed summand -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Refinement

theorem together {G H : Type} [Group G] [Group H] {R : Option (Row G)} {S : Option (Row H)}
    (h : (unchanged R).InCoordinates) (k : (unchanged S).InCoordinates) :
    (unchanged (pairRows R S)).InCoordinates := by
  cases R with
  | none => exact inCoordinates_empty
  | some r =>
    cases S with
    | none => exact inCoordinates_empty
    | some s =>
      have ha : Function.Bijective r.incl := h ()
      have hb : Function.Bijective s.incl := k ()
      exact inCoordinates_single (r.prod s) (ha.prodMap hb)

end Refinement

namespace IntegralTerms

theorem coordinates {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s)) (i : Branch)
    (w : Signs) (k : SourceIndex s w) : (list h i w k).InCoordinates := by
  cases s with
  | B =>
    obtain ⟨b,k⟩ := k
    cases k with
    | inl y | inr y =>
      exact Refinement.together
        (Refinement.full_source (c := Bpart xs .B) rfl (badSource .B b) (inducing_inj _ _ b))
        (Refinement.full_source (c := Gpart xs .B) rfl (bSource y.val) (bSource_inj y.val))
  | C =>
    exact (EvenSources.inCoordinates (A := Bpart xs .C) rfl
      (inducing_inj _ _ k.1) (EvenSources.badC k.1)).product
        (Refinement.full_source (c := Gpart xs .C) rfl (datum .C k.2.val)
          (inducing_inj _ _ k.2.val))
  | M =>
    exact (Refinement.full_source (c := Bpart xs .M) rfl (badSource .M k.1)
      (inducing_inj _ _ k.1)).product
        (EvenSources.inCoordinates (A := Gpart xs .M) rfl
          (inducing_inj _ _ k.2.val) (EvenSources.goodM k.2.val))
  | D =>
    exact (EvenSources.inCoordinates (A := Bpart xs .D) rfl
      (inducing_inj _ _ k.1) (EvenSources.badD k.1)).product
        (EvenReal.matrix_coordinates k.2.val.1 k.2.val.2.1.1 k.2.val.2.1.2
          k.2.val.2.2.1 k.2.val.2.2.2 (A := Gpart xs .D) rfl)
  | Cstar =>
    exact (symplecticStarData (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Cstar i) (d := Gpart xs .Cstar) rfl (cDatum k.val)
      (inducing_inj _ _ k.val)).prop.2
  | Dstar =>
    exact (orthogonalStarData (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Dstar i) (d := Gpart xs .Dstar) rfl k.val.1 k.val.2.1).prop.2

end IntegralTerms

end BMSZ.Counting.Cartans
