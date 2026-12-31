import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.LieRealExtension
import CombUnipotent.Howe.PositiveInvariant
import CombUnipotent.Howe.PositiveDisjoint
import CombUnipotent.Howe.PositiveDecompose

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Analysis.Polar.Lie Analysis.RootDensity

/-- Finite compact multiplicities give invariant orthogonal complements for the full pair. -/
theorem invariant_splitting [FiniteDimensional ℂ V]
    (hs : Sheet s) (hf : FiniteTypes M.K) (hU : M.Invariant U)
    (he : ∀ x y, conj (B y x) = B x y)
    (hB : ∀ x, x ≠ 0 → 0 < (B x x).re)
    (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y)
    (hl : ∀ a : real Q, ∀ x y, B (M.D (realInclusion Q a) x) y + B x (M.D (realInclusion Q a) y) = 0) :
    M.Invariant (U.orthogonalBilin B) ∧ IsCompl U (U.orthogonalBilin B) := by
  refine ⟨invariant_orthogonal hs hU hk hl, ?_⟩
  refine ⟨disjoint_orthogonal (S := U) hB, ?_⟩
  rw [codisjoint_iff]
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y, hy, hxy⟩ := decompose hs hf hU.1 he hB hk x
  have hmem : y + (x - y) ∈ U ⊔ U.orthogonalBilin B :=
    (U ⊔ U.orthogonalBilin B).add_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right hxy)
  have heq : y + (x - y) = x := by abel
  rwa [heq] at hmem

end BMSZ.AC.PositiveQuotient
