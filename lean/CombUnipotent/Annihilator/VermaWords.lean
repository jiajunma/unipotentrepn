import CombUnipotent.Annihilator.NegativeWords
import CombUnipotent.Annihilator.Quotients

/-!
# Ordered monomials in the ordinary Verma presentation

The input is a vector space basis with prescribed negative exponents.
It contains no weight, multiplicity or orbit comparison.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

/-- Exponents of the fixed negative root vectors. -/
abbrev Exponents := R.positive → ℕ

def counts (l : List R.positive) : R.Exponents := fun a ↦ l.count a

def WordBasis (M : Fibre D.U) (v : M.V) : Prop :=
  ∃ b : Basis R.Exponents ℂ M.V, ∀ m, ∃ l : List R.positive, R.counts l = m ∧
    b m = M.d (word R.lower l) v

def VermaPBW : Prop :=
  ∀ (ν : B.Weight) (M : Fibre D.U) (v : M.V), PBW.relations M v = R.relations ν →
    (∀ x, ∃ u, M.d u v = x) → R.WordBasis M v

/-- The canonical quotient is available without a choice of a highest
weight category or a system of simple labels. -/
def presented (ν : B.Weight) := differentiated D.U (R.verma ν)

def vector (ν : B.Weight) : (R.presented ν).V := (R.relations ν).mkQ 1

theorem acts (ν : B.Weight) (u : D.U) :
    (R.presented ν).d u (R.vector ν) = (R.relations ν).mkQ u := by
  change u • (R.relations ν).mkQ 1 = _
  rw [← map_smul,smul_eq_mul,mul_one]

theorem presented_kernel (ν : B.Weight) :
    PBW.relations (R.presented ν) (R.vector ν) = R.relations ν := by
  ext u
  change (R.presented ν).d u (R.vector ν) = 0 ↔ _
  rw [R.acts]
  exact Submodule.Quotient.mk_eq_zero _

theorem presented_cyclic (ν : B.Weight) (x : (R.presented ν).V) :
    ∃ u, (R.presented ν).d u (R.vector ν) = x := by
  obtain ⟨u,hu⟩ := (R.relations ν).mkQ_surjective x
  exact ⟨u,(R.acts ν u).trans hu⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

class OrdinaryBasis {D : LieData} {B : Flag D} (R : B.Roots) : Prop where
  monomials : R.VermaPBW

end BMSZ.LocalAssumptions
