import CombUnipotent.Annihilator.OrbitInput

/-! # The root-theoretic data for the operator growth argument -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

/-- Fix the negative root vector in the normalized bracket pair. -/
def negative (a : R.positive) : D.L := (R.root_pair a.val a.prop).choose_spec.choose

theorem negative_root (a : R.positive) : B.HasRoot (-a.val) (R.negative a) :=
  (R.root_pair a.val a.prop).choose_spec.choose_spec.2.1

def lower (a : R.positive) : D.U := D.gen (R.negative a)

theorem lower_mem (a : R.positive) : R.lower a ∈ D.pbw.filt.V :=
  (D.pbw.gen (R.negative a)).prop

def Generates (ν : B.Weight) (M : Fibre D.U) (v : M.V) : Prop :=
  R.relations ν ≤ PBW.relations M v ∧ ∀ x, ∃ u, M.d u v = x

def Lowered : Prop :=
  ∀ (ν : B.Weight) (M : Fibre D.U) (v : M.V), R.Generates ν M v →
    Submodule.span ℂ (Set.range fun l ↦ M.d (word R.lower l) v) = ⊤

def HeightBound : Prop :=
  ∃ c : ℕ, ∀ (k : ℕ) (u : D.U), u ∈ D.pbw.filt.V ^ k → ∀ l : List R.positive,
    c * k < l.length → iter R.lower u l = 0

end Flag.Roots
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

class Lowering {D : LieData} {B : Flag D} (R : B.Roots) : Prop where
  words : R.Lowered

class NegativeHeight {D : LieData} {B : Flag D} (R : B.Roots) : Prop where
  height : R.HeightBound

end BMSZ.LocalAssumptions
