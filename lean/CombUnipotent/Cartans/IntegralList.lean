import CombUnipotent.Cartans.OrdinaryTerms
import CombUnipotent.Cartans.QuaternionicTerms

/-! # Integral Cartan terms for all six classical series -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace IntegralTerms

variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s)) (i : Branch) (w : Signs)

/-- The integral orbits, retaining the signed action and both orientation choices. -/
def list (k : SourceIndex s w) : Refinement (modelRow h i w k) := by
  cases s with
  | B => exact Refinement.unchanged _
  | C => exact symplectic i w h k
  | M => exact metaplectic i w h k
  | D => exact orthogonal i w h k
  | Cstar =>
    exact (symplecticStar (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Cstar i) (d := Gpart xs .Cstar) rfl (cDatum k.val)
      (inducing_inj _ _ k.val)).val
  | Dstar =>
    exact (orthogonalStar (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Dstar i) (d := Gpart xs .Dstar) rfl k.val.1 k.val.2.1).val

theorem contribution (k : SourceIndex s w) (g : integralPair xs s) :
    (∑ j, ((list h i w k).row j).trace g) = sources h i w k g := by
  rw [Refinement.character,modelRow_trace]

theorem size_B (h : DualOrbit xs (root .B)) (k : SourceIndex .B w) :
    (list h i w k).size = if (modelRow h i w k).isSome then 1 else 0 :=
  Refinement.size_unchanged _

theorem size_Cstar (h : DualOrbit xs (root .Cstar)) (k : SourceIndex .Cstar w) :
    (list h i w k).size =
      if (Gpart xs .Cstar).S.rank = (cDatum k.val).rank then
        if (Bad.half (badDiagram h) true).card = 0 then 1 else 2 else 0 :=
  (symplecticStar (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Cstar i) (d := Gpart xs .Cstar) rfl (cDatum k.val)
    (inducing_inj _ _ k.val)).prop

theorem size_Dstar (h : DualOrbit xs (root .Dstar)) (k : SourceIndex .Dstar w) :
    (list h i w k).size =
      if (Gpart xs .Dstar).S.rank = (dSource k.val.1 k.val.2.1).rank then
        if (Bad.half (badDiagram h) true).card = 0 ∨ (Gpart xs .Dstar).S.rank = 0
          then 1 else 2 else 0 :=
  (orthogonalStar (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Dstar i) (d := Gpart xs .Dstar) rfl k.val.1 k.val.2.1).prop

end IntegralTerms

end BMSZ.Counting.Cartans
