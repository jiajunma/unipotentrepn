import CombUnipotent.Cartans.LocalRows

/-! # An explicit coset realization of all six Cartan source lists -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

def Presentation {G : Type} [Group G] (f : G → ℂ) := {R : Option (Row G) // rowTrace R = f}

def ordinaryRows (c d : Component) (S T : Source)
    (hs : Function.Injective S.incl) (ht : Function.Injective T.incl) :
    Presentation (external (sourceTrace c S) (sourceTrace d T)) :=
  ⟨pairRows (rowOf c S hs) (rowOf d T ht),by rw [pairRows_trace,rowOf_trace,rowOf_trace]⟩

variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s)) (i : Branch)
variable (w : Signs)

/-- These coset spaces and their sign maps use only the discrete
parameters and the dimensions. A wrong-rank entry has no points. -/
def presentation (k : SourceIndex s w) : Presentation (sources h i w k) := by
  cases s with
  | B =>
    obtain ⟨b,k⟩ := k
    cases k with
    | inl y | inr y =>
      exact ordinaryRows (Bpart xs .B) (Gpart xs .B) (badSource .B b) (bSource y.val)
        (inducing_inj _ _ b) (bSource_inj y.val)
  | C =>
    exact ordinaryRows (Bpart xs .C) (Gpart xs .C) (badSource .C k.1) (datum .C k.2.val)
      (inducing_inj _ _ k.1) (inducing_inj _ _ k.2.val)
  | M =>
    exact ordinaryRows (Bpart xs .M) (Gpart xs .M) (badSource .M k.1) (datum .M k.2.val)
      (inducing_inj _ _ k.1) (inducing_inj _ _ k.2.val)
  | D =>
    exact ordinaryRows (Bpart xs .D) (Gpart xs .D) (badSource .D k.1) (datum .D k.2.val)
      (inducing_inj _ _ k.1) (inducing_inj _ _ k.2.val)
  | Cstar =>
    exact ⟨_,symplecticRow_trace (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Cstar i) (d := Gpart xs .Cstar) rfl (cDatum k.val)
      (inducing_inj _ _ k.val)⟩
  | Dstar =>
    exact ⟨_,orthogonalRow_trace (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Dstar i) (d := Gpart xs .Dstar) rfl k.val.1 k.val.2.1⟩

def modelRow (k : SourceIndex s w) : Option (Row (integralPair xs s)) :=
  (presentation h i w k).val

theorem modelRow_trace (k : SourceIndex s w) :
    rowTrace (modelRow h i w k) = sources h i w k :=
  (presentation h i w k).prop

end BMSZ.Counting.Cartans
