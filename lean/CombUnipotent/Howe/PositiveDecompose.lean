import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.PositiveSaturation
import CombUnipotent.Howe.PositiveResidual
import CombUnipotent.Howe.PositiveRestriction

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- Finite multiplicities suffice for algebraic orthogonal decomposition. -/
theorem decompose [FiniteDimensional ℂ V] (hs : Sheet s) (hf : FiniteTypes M.K)
    (hU : M.Stable U) (he : ∀ x y, conj (B y x) = B x y)
    (hB : ∀ x, x ≠ 0 → 0 < (B x x).re)
    (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y)
    (x : X) : ∃ y ∈ U, x - y ∈ U.orthogonalBilin B := by
  obtain ⟨R, hRfd, hxR, hRstab⟩ := saturation hf x
  haveI hRinst : FiniteDimensional ℂ R := hRfd
  let f : ↥(R ⊓ U) →ₗ[ℂ] R := Submodule.inclusion inf_le_left
  haveI hIinst : FiniteDimensional ℂ ↥(R ⊓ U) :=
    FiniteDimensional.of_injective (K := ℂ) (V := ↥(R ⊓ U)) (V₂ := ↥R) f
      (Submodule.inclusion_injective inf_le_left)
  obtain ⟨y, hy, hyorth⟩ :=
    finite_residual (B := B) (S := R ⊓ U) he hB x
  refine ⟨y, hy.2, ?_⟩
  apply orthogonal_from_slice (M := M) (R := R) (U := U) hs hU he hB hk hRstab
  · exact R.sub_mem hxR hy.1
  · exact hyorth

end BMSZ.AC.PositiveQuotient
