import CombUnipotent.CountingProof.WeylReciprocity
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Finite-dimensional irreducible complex actions of Cartan groups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module

/-- The finite-dimensional algebraic part of the irreducibility condition.
Regularity as a function of the group variable is treated separately. -/
structure FiniteIrrep (G : Type) [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  act : Representation ℂ G V
  simple : act.IsIrreducible

attribute [instance] FiniteIrrep.add FiniteIrrep.mod FiniteIrrep.finite

variable {G : Type} [Group G]

theorem irreducible_of_dimension_one {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (h : finrank ℂ V = 1) : ρ.IsIrreducible := by
  have : IsSimpleModule ℂ V := isSimpleModule_iff_finrank_eq_one.mpr h
  have : IsSimpleOrder (Submodule ℂ V) := (isSimpleModule_iff ℂ V).mp inferInstance
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun he ↦
    bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule he)⟩⟩
  refine ⟨fun W ↦ ?_⟩
  · exact (eq_bot_or_eq_top W.toSubmodule).imp
      (fun he ↦ Subrepresentation.toSubmodule_injective he)
      (fun he ↦ Subrepresentation.toSubmodule_injective he)

def FiniteIrrep.line (χ : G →* ℂ) : FiniteIrrep G where
  V := ℂ
  act := characterLine χ
  simple := irreducible_of_dimension_one _ (finrank_self ℂ)

theorem FiniteIrrep.line_apply (χ : G →* ℂ) (g : G) (v : ℂ) :
    (FiniteIrrep.line χ).act g v = χ g * v := rfl

theorem FiniteIrrep.dimension [IsMulCommutative G] (P : FiniteIrrep G) : finrank ℂ P.V = 1 := by
  have := P.simple
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative P.act

def FiniteIrrep.setoid (G : Type) [Group G] : Setoid (FiniteIrrep G) where
  r P Q := Nonempty (P.act.Equiv Q.act)
  iseqv := {
    refl := fun P ↦ ⟨Representation.Equiv.refl P.act⟩
    symm := fun ⟨f⟩ ↦ ⟨f.symm⟩
    trans := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩ }

abbrev IrrepClasses (G : Type) [Group G] := Quotient (FiniteIrrep.setoid G)

def FiniteIrrep.classOf (P : FiniteIrrep G) : IrrepClasses G := Quotient.mk _ P

theorem FiniteIrrep.class_eq (P Q : FiniteIrrep G) :
    P.classOf = Q.classOf ↔ Nonempty (P.act.Equiv Q.act) := Quotient.eq

end BMSZ.Counting.Symmetric.Marked
