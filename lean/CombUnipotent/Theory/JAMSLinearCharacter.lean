import CombUnipotent.Theory.JAMSFlagPresentation
import CombUnipotent.Theory.JAMSCyclicDescent
import CombUnipotent.Annihilator.CentreReduction
import Mathlib.LinearAlgebra.StdBasis

/-! # Harish-Chandra characters on the actual type A enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The central character supplied by the center theorem on the standard flag. -/
def flagChar (B : Basis (Fin n) ℂ V) (l : List ℤ) :
    Subalgebra.center ℂ (endData V).U →ₐ[ℂ] ℂ :=
  ((roots B (Equiv.refl _)).centre_theorem.system).χ (flagWeight B l)

/-- Its pullback to the center of the actual matrix enveloping algebra. -/
def basisChar (B : Basis (Fin n) ℂ V) (l : List ℤ) :
    Subalgebra.center ℂ (Family.linear.U n) →ₐ[ℂ] ℂ :=
  pullCharacter (linearModel B) (flagChar B l)

/-- The concrete character on the standard complex column space. -/
def linearChar (n : ℕ) (l : List ℤ) :
    Subalgebra.center ℂ (Family.linear.U n) →ₐ[ℂ] ℂ :=
  basisChar (Pi.basisFun ℂ (Fin n)) l

end BMSZ.Theory.Paper.JAMS.Family
