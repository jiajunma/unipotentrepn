import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- Orthogonality is stable under every element over the compact real form. -/
theorem real_stable (hU : M.Stable U) (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y) :
    ∀ k : s.realCompact, ∀ x ∈ U.orthogonalBilin B, M.K k.val x ∈ U.orthogonalBilin B := by
  intro k x hx
  rw [Submodule.mem_orthogonalBilin] at hx ⊢
  intro u hu
  have hku : M.K ((k.val)⁻¹) u ∈ U := hU ((k.val)⁻¹) u hu
  have h0 : B (M.K ((k.val)⁻¹) u) x = 0 := hx _ hku
  have heq : M.K k.val (M.K ((k.val)⁻¹) u) = u := by
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have h := hk k (M.K ((k.val)⁻¹) u) x
  rw [heq, h0] at h
  exact h

end BMSZ.AC.PositiveQuotient
