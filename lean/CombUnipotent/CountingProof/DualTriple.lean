import CombUnipotent.CountingProof.DualModels
import CombUnipotent.CountingProof.NeutralBasis

/-! # Triples in the complex dual Lie algebra

Use the three bracket equations in the Lie subalgebra itself.
The zero representation occurs for the zero orbit. The row
condition is read from the raising operator alone, using its
ranks in the standard representation before passing to any
central quotient.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

structure Triple (D : Model n f V) where
  H : lie D
  E : lie D
  F : lie D
  ef : ⁅E, F⁆ = H
  he : ⁅H, E⁆ = (2 : ℂ) • E
  hf : ⁅H, F⁆ = (-2 : ℂ) • F

def ofSl2 {H E F : lie D} (h : IsSl2Triple H E F) : Triple D :=
  ⟨H, E, F, h.lie_e_f, h.lie_h_e_smul ℂ, by rw [neg_smul]; exact h.lie_lie_smul_f ℂ⟩

def trivial (D : Model n f V) : Triple D :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

def operators (A : Triple D) : Neutral.Triple V where
  H := A.H.val
  E := A.E.val
  F := A.F.val
  ef x := DFunLike.congr_fun (congrArg Subtype.val A.ef) x
  he x := DFunLike.congr_fun (congrArg Subtype.val A.he) x
  hf x := DFunLike.congr_fun (congrArg Subtype.val A.hf) x

theorem nilpotent (A : Triple D) : IsNilpotent A.E.val :=
  Neutral.raising_nilpotent (operators A)

structure Rows (X : lie D) (xs : DualPart) : Prop where
  sorted : xs.SortedGE
  positive : ∀ d ∈ xs, 0 < d
  ranks : ∀ r : ℕ, powerRank X.val r = (xs.map (· - r)).sum

theorem Rows.size {X : lie D} (h : Rows X xs) : xs.sum = dimension n f := by
  have h₀ := h.ranks 0
  simpa using h₀.symm.trans ((rank_zero _).trans D.size)

theorem Rows.columns {X : lie D} (h : Rows X xs) :
    HasColumns X.val (diagram xs h.sorted).transpose.colLens :=
  (Neutral.ranks_of_rows h.sorted X.val).mpr h.ranks

open Diagonal

theorem rows_basis (A : Triple D) (h : Rows A.E xs) :
    ∃ b : Basis (↥(diagram xs h.sorted).cells) ℂ V,
      ∀ c, A.H.val (b c) = (stringWeight c : ℂ) • b c :=
  Neutral.neutral_basis (operators A) h.sorted h.columns

end BMSZ.Counting.DualGroup
