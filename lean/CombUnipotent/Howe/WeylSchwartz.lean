import CombUnipotent.Howe.WeylCentral
import CombUnipotent.Analysis.NativePolynomialModel

/-!
# The invariant images on the full Schwartz model

Keep the given symplectic basis of the normalized Schrödinger
pair. The source and target are the original skew matrix algebras.
No polynomial quotient, nonvanishing or descent is assumed.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open Analysis Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Fock.Schrodinger CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem schrodingerCCR : Quantization.CCR (S.space.howeSpace A.space P.model.howe)
    (op P.model.basis) :=
  ccr P.model.basis rfl

def schrodingerTarget :
    AC.Symbols.algebra S.space →ₐ[ℂ] Module.End ℂ (Analysis.Model P.dim) :=
  targetWeyl P.model.howe (schrodingerCCR P)

def schrodingerSource :
    AC.Symbols.algebra A.space →ₐ[ℂ] Module.End ℂ (Analysis.Model P.dim) :=
  sourceWeyl P.model.howe (schrodingerCCR P)

theorem schrodinger_intersection :
    (fullInvariants S.space).map (schrodingerTarget P) =
      (schrodingerTarget P).range ⊓ (schrodingerSource P).range ∧
    (fullInvariants A.space).map (schrodingerSource P) =
      (schrodingerTarget P).range ⊓ (schrodingerSource P).range := by
  let : Nontrivial (Analysis.Model P.dim) :=
    ⟨_,_,Analysis.Heisenberg.vector_nonzero P.dim⟩
  exact invariant_intersection P.model.howe (schrodingerCCR P)

theorem schrodinger_images :
    (fullInvariants S.space).map (schrodingerTarget P) =
      (fullInvariants A.space).map (schrodingerSource P) :=
  (schrodinger_intersection P).1.trans (schrodinger_intersection P).2.symm

end BMSZ.Howe
