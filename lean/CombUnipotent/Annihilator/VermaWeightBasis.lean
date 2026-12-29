import CombUnipotent.Annihilator.VermaCoordinates
import CombUnipotent.Annihilator.VermaEigen
import CombUnipotent.Annihilator.PositiveCone
import CombUnipotent.Annihilator.ChamberDirection

/-! # A basis independent of the parameter for each relative weight
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def exponentBasis (ν : B.Weight) : Basis R.Exponents ℂ (R.presented ν).V :=
  (R.presentedBasis ν).reindex R.multiplicities

theorem exponent_apply (ν : B.Weight) (m : R.Exponents) :
    R.exponentBasis ν m =
      (R.presented ν).d (word R.lower (R.multiplicities.symm m).toList) (R.vector ν) := by
  rw [exponentBasis,Basis.reindex_apply,R.presented_basis_apply]

theorem exponent_eigen (ν : B.Weight) :
    B.EigenBasis (M := R.presented ν) (R.exponentBasis ν)
      (fun m ↦ ν - R.rho - R.total m) := by
  intro m
  rw [R.exponent_apply]
  have h := R.weight_word (R.presented_kernel ν).ge (R.multiplicities.symm m).toList
  rwa [R.counts_toList] at h

/-- The fixed index set cuts out the same relative weight at every
shifted parameter. -/
abbrev weightIndex (δ : B.Weight) := {m : R.Exponents // R.total m = δ}

def weightColumns (ν δ : B.Weight) (i : R.weightIndex δ) : (R.presented ν).V :=
  R.exponentBasis ν i.val

theorem columns_independent (ν δ : B.Weight) :
    LinearIndependent ℂ (R.weightColumns ν δ) :=
  (R.exponentBasis ν).linearIndependent.comp Subtype.val Subtype.val_injective

theorem columns_span (ν δ : B.Weight) :
    B.spaceAt (R.presented ν) (ν - δ - R.rho) =
      Submodule.span ℂ (Set.range (R.weightColumns ν δ)) := by
  rw [(R.exponent_eigen ν).span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨⟨m,h⟩,rfl⟩
    have he : R.total m = δ := by
      calc
        R.total m = ν - R.rho - (ν - R.rho - R.total m) := by abel
        _ = δ := by rw [h]; abel
    exact ⟨⟨m,he⟩,rfl⟩
  · rintro ⟨⟨m,h⟩,rfl⟩
    exact ⟨⟨m,by rw [h]; abel⟩,rfl⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
