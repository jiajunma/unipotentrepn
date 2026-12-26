import CombUnipotent.Cartans.Starred

/-! # The two ordinary bad factors and all six lists at a fixed signature -/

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

variable (μ : YoungDiagram) (s : Kind) (p : Pair) (i j : Branch) (w : Signs)

def badFull : Blocks :=
  ⟨Sizes .absent (badRows s),fun k ↦ full (inducing _ _ k) (Bad.half μ true) (Bad.half μ false)⟩

def badEven : Blocks :=
  ⟨Sizes .absent (badRows s),fun k ↦ diag (inducing _ _ k) (Bad.half μ true) i⟩

def atB (γ : RootType) : Blocks :=
  Blocks.atSigns
    ⟨Parameters .Bplus,fun k ↦ full (BSource k.1 k.2.2 k.2.1.1 k.2.1.2) p.1 p.2⟩
    (fun k ↦ (if γ = .Bplus then classicalSign .Bplus k else classicalSign .Bminus k) = w)

def ordinary (γ : RootType) : Blocks :=
  Blocks.atSigns
    ⟨Parameters γ,fun k ↦ full (datum γ k) p.1 p.2⟩ (fun k ↦ classicalSign γ k = w)

def evenAt (γ : RootType) : Blocks :=
  Blocks.atSigns
    ⟨Parameters γ,fun k ↦ restricted (datum γ k) p.1 p.2 j⟩ (fun k ↦ classicalSign γ k = w)

def cStar : Blocks :=
  Blocks.atSigns
    ⟨Sizes (.same true) .absent,fun k ↦ symplectic (dPartition μ) i p.1 p.2 (cDatum k)⟩
    (fun k ↦ signStarC k = w)

def dStar : Blocks :=
  Blocks.atSigns
    ⟨Sizes (.across false) .absent,
      fun k ↦ orthogonal (dPartition μ) i p.1 p.2 k.1 k.2.1⟩ (fun k ↦ signStarD k = w)

def pieces : Blocks :=
  match s with
  | .B => (badFull μ .B).mul ((atB p w .Bplus).add (atB p w .Bminus))
  | .C => (badEven μ .C i).mul (ordinary p w .C)
  | .M => (badFull μ .M).mul (evenAt p j w .M)
  | .D => (badEven μ .D i).mul (evenAt p j w .D)
  | .Cstar => cStar μ p i w
  | .Dstar => dStar μ p i w

def badFullEquiv : (badFull μ s).places ≃ BadTerms μ s :=
  Blocks.one _ _ (fun _ ↦ height_full _ _ _)

def badEvenEquiv : (badEven μ s i).places ≃ DiagonalTerms μ s i :=
  Blocks.one _ _ (fun _ ↦ height_diag _ _ _)

def bEquiv (γ : RootType) : (atB p w γ).places ≃ CellSum.BTerm γ p w :=
  Blocks.signed _ _ _ (fun _ ↦ height_full _ _ _)

def orderedEquiv (γ : RootType) : (ordinary p w γ).places ≃ OrderedAt γ p.1 p.2 w :=
  Blocks.signed _ _ _ (fun _ ↦ height_full _ _ _)

def restrictedEquiv (γ : RootType) :
    (evenAt p j w γ).places ≃ EvenAt γ p.1 p.2 j w :=
  Blocks.signed _ _ _ (fun _ ↦ height_restricted _ _ _ _)

def sympEquiv : (cStar μ p i w).places ≃ CellSum.CStarTerm μ i p w :=
  Blocks.signed _ _ _ (fun _ ↦ height_symplectic _ _ _ _ _)

def orthoEquiv : (dStar μ p i w).places ≃ CellSum.DStarTerm μ i p w :=
  Blocks.signed _ _ _ (fun _ ↦ height_orthogonal _ _ _ _ _ _)

def piecesEquiv : (pieces μ s p i j w).places ≃ CellSum.term μ s i j p w := by
  cases s with
  | B =>
    exact (Blocks.prodEquiv _ _).trans (Equiv.prodCongr (badFullEquiv _ _)
      ((Blocks.sumEquiv _ _).trans (Equiv.sumCongr (bEquiv _ _ _) (bEquiv _ _ _))))
  | C =>
    exact (Blocks.prodEquiv _ _).trans
      (Equiv.prodCongr (badEvenEquiv _ _ _) (orderedEquiv _ _ _))
  | D =>
    exact (Blocks.prodEquiv _ _).trans
      (Equiv.prodCongr (badEvenEquiv _ _ _) (restrictedEquiv _ _ _ _))
  | M =>
    exact (Blocks.prodEquiv _ _).trans
      (Equiv.prodCongr (badFullEquiv _ _) (restrictedEquiv _ _ _ _))
  | Cstar => exact sympEquiv _ _ _ _
  | Dstar => exact orthoEquiv _ _ _ _

end BMSZ.Counting.Cartans
