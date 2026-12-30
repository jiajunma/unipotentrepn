import CombUnipotent.LeviExtension.GeometricResidualMiddle
import CombUnipotent.LeviExtension.WittSeparation

/-! # A residual annihilated by the conjugated grading lifts through the middle tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- A residual annihilated by the conjugated grading lifts through the middle tensor. -/
theorem geometric_conjugation_shape (χ : CoverRing.ring s →ₐ[ℂ] Ω) (c : Ω) (x q : Ω ⊗[ℂ] End ℂ V)
    (hq : geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) = q)
    (hl : q * (x - c • q) = 0)
    (hr : (x - c • q) * q = 0)
    (hn : IsNilpotent (x - c • q)) :
    ∃ y : Ω ⊗[ℂ] End ℂ (middle Q E), IsNilpotent y ∧
      geometricConjugation s χ (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + ((middleLift hE).lTensor Ω y)) = x := by
  obtain ⟨e, he, heinv⟩ := geometric_conjugation_family s χ
  let S : Ω ⊗[ℂ] End ℂ V := e.symm (x - c • q)
  have hS : geometricConjugation s χ S = x - c • q := by
    rw [← he]
    change e (e.symm (x - c • q)) = x - c • q
    exact e.apply_symm_apply _
  have hleft : ((1 : Ω) ⊗ₜ[ℂ] grading hE) * S = 0 := by
    apply (geometric_conjugation_injective s χ)
    rw [map_zero]
    calc
      geometricConjugation s χ
          (((1 : Ω) ⊗ₜ[ℂ] grading hE) * S) =
        geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) *
          geometricConjugation s χ S :=
        geometric_conjugation_lift s χ
          ((1 : Ω) ⊗ₜ[ℂ] grading hE) S
      _ = q * (x - c • q) := by rw [hq, hS]
      _ = 0 := hl
  have hright : S * ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0 := by
    apply (geometric_conjugation_injective s χ)
    rw [map_zero]
    calc
      geometricConjugation s χ
          (S * ((1 : Ω) ⊗ₜ[ℂ] grading hE)) =
        geometricConjugation s χ S *
          geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) :=
        geometric_conjugation_lift s χ
          S ((1 : Ω) ⊗ₜ[ℂ] grading hE)
      _ = (x - c • q) * q := by rw [hS, hq]
      _ = 0 := hr
  have hSn : IsNilpotent S := by
    rcases hn with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply (geometric_conjugation_injective s χ)
    rw [map_zero]
    calc
      geometricConjugation s χ (S ^ n) =
          (geometricConjugation s χ S) ^ n :=
        geometric_conjugation_power s χ S n
      _ = (x - c • q) ^ n := by rw [hS]
      _ = 0 := hn
  refine ⟨(middleLiftCompression hE).lTensor Ω S,
    middle_tensor_nilpotent hE S hleft hright hSn, ?_⟩
  have hrec :
      ((middleLift hE).lTensor Ω)
          ((middleLiftCompression hE).lTensor Ω S) = S :=
    middle_tensor_recovery hE S hleft hright
  calc
    geometricConjugation s χ
        (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) +
          ((middleLift hE).lTensor Ω)
            ((middleLiftCompression hE).lTensor Ω S)) =
      c • geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) +
        geometricConjugation s χ
          (((middleLift hE).lTensor Ω)
            ((middleLiftCompression hE).lTensor Ω S)) := by
      rw [map_add, map_smul]
    _ = c • q + (x - c • q) := by rw [hq, hrec, hS]
    _ = x := by abel

end BMSZ.Theory.LeviExtension.CompactBase
